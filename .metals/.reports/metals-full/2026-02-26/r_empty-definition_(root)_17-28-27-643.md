error id: file:///C:/Users/maxim/Downloads/l3_skeleton_2/l3/compiler/src/l3/CL3ToCPSTranslator.scala:
file:///C:/Users/maxim/Downloads/l3_skeleton_2/l3/compiler/src/l3/CL3ToCPSTranslator.scala
empty definition using pc, found symbol in pc: 
empty definition using semanticdb
empty definition using fallback
non-local guesses:
	 -l3/CL3Literal.Tree.
	 -Tree.
	 -scala/Predef.Tree.
offset: 366
uri: file:///C:/Users/maxim/Downloads/l3_skeleton_2/l3/compiler/src/l3/CL3ToCPSTranslator.scala
text:
```scala
package l3

import l3.{SymbolicCL3TreeModule => S}
import l3.{HighCPSTreeModule => H}
import l3.CL3Literal.* 

object CL3ToCPSTranslator extends (S.Tree => H.Program) {
  def apply(tree: S.Tree): H.Program =
    transform(tree, _ => H.Halt(IntLit(L3Int(0))) )

    def transform(tree : S.Tree, ctx : (H.Atom => H.Tree)): H.Tree = {
      tree match
        case Tree@@.LetRec(x) =>
        case Tree.Let(x) => 
        case Tree.If(x) =>
        case l3.CL3TreeModule.Tree.App(x) =>
        case Tree.Prim(x) =>
        case Tree.Halt(x) =>
        case Tree.Ident(x) =>
        case Tree.Lit(x) =>
      
    }
    
    
}

```


#### Short summary: 

empty definition using pc, found symbol in pc: 