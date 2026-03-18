package l3

import l3.{SymbolicCL3TreeModule => S}
import l3.{HighCPSTreeModule => H}
import l3.{CL3Literal => L}

object CL3ToCPSTranslator extends (S.Tree => H.Program) {
  def apply(tree: S.Tree): H.Program =
    def nonTail(tree: S.Tree)(ctx: H.Atom => H.Tree): H.Tree = {
      given Position = tree.pos
      tree match
        case S.Ident(n) => ctx(n)
        case S.Lit(l) => ctx(l)

        case S.Let(bindings, body) =>
          bindings.foldRight(nonTail(body)(ctx))((binding, acc) =>
            nonTail(binding._2)(a => H.LetP(binding._1, L3ValuePrimitive.Id, Seq(a), acc)))

        case S.LetRec(functions, body) =>
          val tFuns = functions.map(f =>
            val retC = Symbol.fresh(f.name.name + "_ret")
            H.Fun(f.name, retC, f.args, tail(f.body, retC)))
          H.LetF(tFuns, nonTail(body)(ctx))

        case S.App(fun, args) =>
          val retC = Symbol.fresh("app_ret")
          val retV = Symbol.fresh("ret_value")
          nonTail(fun)(f =>
            nonTailMany(args, aList =>
              H.LetC(Seq(H.Cnt(retC, Seq(retV), ctx(retV))),
                H.AppF(f, retC, aList))))

        case S.If(condE, thenE, elseE) =>
          val c = Symbol.fresh("if_ret")
          val r = Symbol.fresh("r")
          val thenC = Symbol.fresh("then")
          val elseC = Symbol.fresh("else")
          H.LetC(Seq(
            H.Cnt(c, Seq(r), ctx(r)),
            H.Cnt(thenC, Seq(), tail(thenE, c)),
            H.Cnt(elseC, Seq(), tail(elseE, c))),
            cond(condE, thenC, elseC))

        case S.Prim(prim: L3TestPrimitive, args) =>
          nonTail(S.If(S.Prim(prim, args), S.Lit(L.BooleanLit(true)), S.Lit(L.BooleanLit(false))))(ctx)

        case S.Prim(prim: L3ValuePrimitive, args) =>
          val result = Symbol.fresh("prim_result")
          nonTailMany(args, aList => H.LetP(result, prim, aList, ctx(result)))

        case S.Halt(arg) =>
          nonTail(arg)(a => H.Halt(a))
    }

    def tail(tree: S.Tree, c: Symbol): H.Tree = {
      given Position = tree.pos
      tree match
        case S.Ident(n) => H.AppC(c, Seq(n))
        case S.Lit(l) => H.AppC(c, Seq(l))

        case S.Let(bindings, body) =>
          bindings.foldRight(tail(body, c))((binding, acc) =>
            nonTail(binding._2)(a => H.LetP(binding._1, L3ValuePrimitive.Id, Seq(a), acc)))

        case S.LetRec(functions, body) =>
          val tFuns = functions.map(f =>
            val retC = Symbol.fresh(f.name.name + "_ret")
            H.Fun(f.name, retC, f.args, tail(f.body, retC)))
          H.LetF(tFuns, tail(body, c))

        case S.App(fun, args) =>
          nonTail(fun)(f =>
            nonTailMany(args, aList =>
              H.AppF(f, c, aList)))

        case S.If(condE, thenE, elseE) =>
          val thenC = Symbol.fresh("then")
          val elseC = Symbol.fresh("else")
          H.LetC(Seq(
            H.Cnt(thenC, Seq(), tail(thenE, c)),
            H.Cnt(elseC, Seq(), tail(elseE, c))),
            cond(condE, thenC, elseC))

        case S.Prim(prim: L3TestPrimitive, args) =>
          tail(S.If(S.Prim(prim, args), S.Lit(L.BooleanLit(true)), S.Lit(L.BooleanLit(false))), c)

        case S.Prim(prim: L3ValuePrimitive, args) =>
          val result = Symbol.fresh("prim_result")
          nonTailMany(args, aList => H.LetP(result, prim, aList, H.AppC(c, Seq(result))))

        case S.Halt(arg) =>
          nonTail(arg)(a => H.Halt(a))
    }

    def cond(tree: S.Tree, ct: Symbol, ce: Symbol): H.Tree = {
      given Position = tree.pos
      tree match
        case S.If(e, S.Lit(L.BooleanLit(false)), S.Lit(L.BooleanLit(false))) =>
          nonTail(e)(_ => H.AppC(ce, Seq()))

        case S.If(e, S.Lit(l1), S.Lit(l2))
            if l1 != L.BooleanLit(false) && l2 != L.BooleanLit(false) =>
          nonTail(e)(_ => H.AppC(ct, Seq()))

        case S.If(e, S.Lit(l), S.Lit(L.BooleanLit(false)))
            if l != L.BooleanLit(false) =>
          cond(e, ct, ce)

        case S.If(e, S.Lit(L.BooleanLit(false)), S.Lit(l))
            if l != L.BooleanLit(false) =>
          cond(e, ce, ct)

        case S.If(e, thenE, S.Lit(L.BooleanLit(false))) =>
          val ac = Symbol.fresh("ac")
          H.LetC(Seq(H.Cnt(ac, Seq(), cond(thenE, ct, ce))),
            cond(e, ac, ce))

        case S.If(e, S.Lit(L.BooleanLit(false)), elseE) =>
          val ac = Symbol.fresh("ac")
          H.LetC(Seq(H.Cnt(ac, Seq(), cond(elseE, ct, ce))),
            cond(e, ce, ac))

        case S.If(e, thenE, S.Lit(l)) if l != L.BooleanLit(false) =>
          val ac = Symbol.fresh("ac")
          H.LetC(Seq(H.Cnt(ac, Seq(), cond(thenE, ct, ce))),
            cond(e, ac, ct))

        case S.If(e, S.Lit(l), elseE) if l != L.BooleanLit(false) =>
          val ac = Symbol.fresh("ac")
          H.LetC(Seq(H.Cnt(ac, Seq(), cond(elseE, ct, ce))),
            cond(e, ct, ac))

        case S.If(e, thenE, elseE) =>
          val thenC = Symbol.fresh("then")
          val elseC = Symbol.fresh("else")
          H.LetC(Seq(
            H.Cnt(thenC, Seq(), cond(thenE, ct, ce)),
            H.Cnt(elseC, Seq(), cond(elseE, ct, ce))),
            cond(e, thenC, elseC))

        case S.Prim(prim: L3TestPrimitive, args) =>
          nonTailMany(args, aList => H.If(prim, aList, ct, ce))

        case other =>
          nonTail(other)(a => H.If(L3TestPrimitive.Eq, Seq(a, L.BooleanLit(false)), ce, ct))
    }

    def nonTailMany(trees: Seq[S.Tree], ctx: Seq[H.Atom] => H.Tree)(using Position): H.Tree = {
      trees match
        case Seq() => ctx(Seq())
        case t +: rest =>
          nonTail(t)(a => nonTailMany(rest, atoms => ctx(a +: atoms)))
    }

    nonTail(tree)(_ => H.Halt(L.IntLit(L3Int(0))))
}
