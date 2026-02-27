error id: BD3821EB8121F025C4807DC58C1C7C5F
file:///C:/Users/maxim/Downloads/l3_skeleton_2/l3/compiler/src/l3/CL3ToCPSTranslator.scala
### java.lang.IndexOutOfBoundsException: 0

occurred in the presentation compiler.



action parameters:
offset: 403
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
        case S.Ident(n) => ctx(n)
        case S.Lit(l@@)
    }
    
    
}

```


presentation compiler configuration:
Scala version: 3.8.1-bin-nonbootstrapped
Classpath:
<WORKSPACE>\compiler\.bloop\root\bloop-bsp-clients-classes\classes-Metals-g4Soy36wREGgai_Yz593qg== [exists ], <HOME>\AppData\Local\bloop\cache\semanticdb\com.sourcegraph.semanticdb-javac.0.11.2\semanticdb-javac-0.11.2.jar [exists ], <HOME>\AppData\Local\Coursier\cache\v1\https\repo1.maven.org\maven2\org\scala-lang\scala3-library_3\3.8.1\scala3-library_3-3.8.1.jar [exists ], <HOME>\AppData\Local\Coursier\cache\v1\https\repo1.maven.org\maven2\com\lihaoyi\fastparse_3\3.1.1\fastparse_3-3.1.1.jar [exists ], <HOME>\AppData\Local\Coursier\cache\v1\https\repo1.maven.org\maven2\org\typelevel\paiges-core_3\0.4.4\paiges-core_3-0.4.4.jar [exists ], <HOME>\AppData\Local\Coursier\cache\v1\https\repo1.maven.org\maven2\org\scala-lang\scala-library\3.8.1\scala-library-3.8.1.jar [exists ], <HOME>\AppData\Local\Coursier\cache\v1\https\repo1.maven.org\maven2\com\lihaoyi\sourcecode_3\0.4.0\sourcecode_3-0.4.0.jar [exists ], <HOME>\AppData\Local\Coursier\cache\v1\https\repo1.maven.org\maven2\com\lihaoyi\geny_3\1.1.0\geny_3-1.1.0.jar [exists ], <WORKSPACE>\compiler\.bloop\root\bloop-bsp-clients-classes\classes-Metals-g4Soy36wREGgai_Yz593qg==\META-INF\best-effort [missing ]
Options:
-feature -deprecation -unchecked -encoding utf-8 -Wunused:all -language:implicitConversions -Xsemanticdb -sourceroot <WORKSPACE>\compiler -Ywith-best-effort-tasty




#### Error stacktrace:

```
scala.collection.LinearSeqOps.apply(LinearSeq.scala:134)
	scala.collection.LinearSeqOps.apply$(LinearSeq.scala:38)
	scala.collection.immutable.List.apply(List.scala:83)
	dotty.tools.pc.InferCompletionType$.inferType(InferExpectedType.scala:94)
	dotty.tools.pc.InferCompletionType$.inferType(InferExpectedType.scala:62)
	dotty.tools.pc.completions.Completions.advancedCompletions(Completions.scala:543)
	dotty.tools.pc.completions.Completions.completions(Completions.scala:131)
	dotty.tools.pc.completions.CompletionProvider.completions(CompletionProvider.scala:139)
	dotty.tools.pc.ScalaPresentationCompiler.complete$$anonfun$1(ScalaPresentationCompiler.scala:197)
	scala.meta.internal.pc.CompilerAccess.withSharedCompiler(CompilerAccess.scala:149)
	scala.meta.internal.pc.CompilerAccess.$anonfun$1(CompilerAccess.scala:93)
	scala.meta.internal.pc.CompilerAccess.onCompilerJobQueue$$anonfun$1(CompilerAccess.scala:210)
	scala.meta.internal.pc.CompilerJobQueue$Job.run(CompilerJobQueue.scala:153)
	java.base/java.util.concurrent.ThreadPoolExecutor.runWorker(ThreadPoolExecutor.java:1090)
	java.base/java.util.concurrent.ThreadPoolExecutor$Worker.run(ThreadPoolExecutor.java:614)
	java.base/java.lang.Thread.run(Thread.java:1474)
```
#### Short summary: 

java.lang.IndexOutOfBoundsException: 0