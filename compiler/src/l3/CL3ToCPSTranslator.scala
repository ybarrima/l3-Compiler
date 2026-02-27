package l3

import l3.{SymbolicCL3TreeModule => S}
import l3.{HighCPSTreeModule => H}
import l3.{CL3Literal => L}

object CL3ToCPSTranslator extends (S.Tree => H.Program) {
  def apply(tree: S.Tree): H.Program =
    transform(tree, _ => H.Halt(L.IntLit(L3Int(0))) )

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

    }
    
    
}
