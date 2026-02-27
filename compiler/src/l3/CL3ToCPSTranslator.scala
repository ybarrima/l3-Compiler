package l3

import l3.{SymbolicCL3TreeModule => S}
import l3.{HighCPSTreeModule => H}
import l3.CL3Literal.* 

object CL3ToCPSTranslator extends (S.Tree => H.Program) {
  def apply(tree: S.Tree): H.Program =
    transform(tree, _ => H.Halt(IntLit(L3Int(0))) )

    def transform(tree : S.Tree, ctx : (H.Atom => H.Tree)): H.Tree = {
      given Position = tree.pos

      tree match
        case S.Ident(n) => ctx(n)
        case S.Lit(l) => ctx(l)
        
    }
    
    
}
