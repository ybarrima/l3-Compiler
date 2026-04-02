package l3
import l3.{FlatCPSTreeModule => F}
import l3.{LowCPSTreeModule => L}


object CPSHoister extends (L.Tree => F.Program) {
  def apply(tree: L.Tree): F.Program =

    // handle conversion from L to F 
    def removeFunctions(tree: L.Tree): F.Body =
      tree match
        case L.LetF(_, body) => removeFunctions(body)
        case L.LetC(cnts, body) =>
          F.LetC(cnts.map(c => F.Cnt(c.name, c.args, removeFunctions(c.body))), removeFunctions(body))
        case L.LetP(name, prim, args, body) => F.LetP(name, prim, args, removeFunctions(body))
        case L.AppF(fun, retC, args) => F.AppF(fun, retC, args)
        case L.AppC(cnt, args) => F.AppC(cnt, args)
        case L.If(cond, args, thenC, elseC) => F.If(cond, args, thenC, elseC)
        case L.Halt(arg) => F.Halt(arg)

    def findFunctions(tree: L.Tree): Seq[F.Fun] =
      tree match
        case L.LetF(funs, body) =>
          val hoisted = funs.map(f => F.Fun(f.name, f.retC, f.args, removeFunctions(f.body)))
          val nestedInFuns = funs.flatMap(f => findFunctions(f.body))
          hoisted ++ nestedInFuns ++ findFunctions(body)
        case L.LetC(cnts, body) => cnts.flatMap(c => findFunctions(c.body)) ++ findFunctions(body)
        case L.LetP(_, _, _, body) => findFunctions(body)
        case _ => Nil


    F.LetF(findFunctions(tree), removeFunctions(tree))
}
