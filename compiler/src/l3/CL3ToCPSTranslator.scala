package l3

import l3.{SymbolicCL3TreeModule => S}
import l3.{HighCPSTreeModule => H}
import l3.{CL3Literal => L}

object CL3ToCPSTranslator extends (S.Tree => H.Program) {
  def apply(tree: S.Tree): H.Program =
    def transform(tree : S.Tree, ctx : (H.Atom => H.Tree)): H.Tree = {
      given Position = tree.pos

      tree match
        case S.Ident(n) => ctx(n) 
        case S.Lit(l) => ctx(l)

        case S.Let(bindings : Seq[(S.Name, S.Tree)], body : S.Tree) =>
          val tBody = transform(body, ctx)
          bindings.foldRight(tBody)((binding, acc) => transform(binding._2, (a : H.Atom) => H.LetP(binding._1, L3ValuePrimitive.Id, Seq(a), acc)))
        
        case S.LetRec(functions : Seq[S.Fun], body : S.Tree) =>
          val tBody = transform(body, ctx)
          val tFuns : Seq[H.Fun] = functions.map(f =>
            val retC = Symbol.fresh(f.name.name + "_ret")
            H.Fun(f.name, retC, f.args, transform(f.body, (a : H.Atom) => H.AppC(retC, Seq(a)))))
          H.LetF(tFuns, tBody)
        
        case S.App(fun : S.Tree, args : Seq[S.Tree]) =>
          val retC = Symbol.fresh("app_ret")
          val retV = Symbol.fresh("ret_value")
          transform(fun, f =>
            transformMany(args, aList =>
              H.LetC(Seq(H.Cnt(retC, Seq(retV), ctx(retV))),
                H.AppF(f, retC, aList))))
        
        case S.If(cond : S.Tree, thenP : S.Tree, elseP : S.Tree) =>
          cond match
            case S.Prim(prim : L3TestPrimitive, args : Seq[S.Tree]) =>
              val thenC = Symbol.fresh("then")
              val elseC = Symbol.fresh("else")
              val retC = Symbol.fresh("if_else_ret")
              val cntV = Symbol.fresh("cnt_value")
              H.LetC(
                Seq(
                  H.Cnt(retC, Seq(cntV), ctx(cntV)),
                  H.Cnt(thenC, Seq(), transform(thenP, a => H.AppC(retC, Seq(a)))),
                  H.Cnt(elseC, Seq(), transform(elseP, a => H.AppC(retC, Seq(a))))
                ),
                transformMany(args, aList => H.If(prim, aList, thenC, elseC))
              )
            case _ =>
              transform(S.If(S.Prim(L3TestPrimitive.Eq, Seq(cond, S.Lit(L.BooleanLit(false)))), elseP, thenP), ctx)

        case S.Prim(prim : L3TestPrimitive, args : Seq[S.Tree]) =>
          transform(S.If(S.Prim(prim, args), S.Lit(L.BooleanLit(true)), S.Lit(L.BooleanLit(false))), ctx)

        case S.Prim(prim : L3ValuePrimitive, args : Seq[S.Tree]) =>
          val result = Symbol.fresh("prim_result")
          transformMany(args, aList => H.LetP(result, prim, aList, ctx(result)))

        case S.Halt(arg : S.Tree) =>
          transform(arg, a => H.Halt(a))

    }

    def transformMany(trees: Seq[S.Tree], ctx: Seq[H.Atom] => H.Tree)(using Position): H.Tree = {
      trees match
        case Seq() => ctx(Seq())
        case t +: rest =>
          transform(t, a => transformMany(rest, atoms => ctx(a +: atoms)))
    }

    transform(tree, _ => H.Halt(L.IntLit(L3Int(0))) )
}
