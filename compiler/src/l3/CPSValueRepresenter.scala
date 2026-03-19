package l3

import l3.{HighCPSTreeModule => H}
import l3.{LowCPSTreeModule => L}
import l3.{CL3Literal => CL3L}
import l3.{L3ValuePrimitive => L3VP}
import l3.{L3TestPrimitive => L3TP}
import l3.{CPSValuePrimitive => CpsVP}
import l3.{CPSTestPrimitive => CpsTp}

object CPSValueRepresenter extends (H.Tree => L.Tree) {
  def apply(tree: H.Tree): L.Tree = transform(tree)

  // --- Helper: create a LetP with a fresh temporary name ---
  private def tempLetP(prim: CPSValuePrimitive, args: Seq[L.Atom])
                      (body: Symbol => L.Tree): L.Tree = {
    val t = Symbol.fresh("t")
    L.LetP(t, prim, args, body(t))
  }

  // --- Main tree transformation ---
  private def transform(tree: H.Tree): L.Tree = tree match {
    case H.LetF(funs, body) =>
      L.LetF(
        funs.map(f => L.Fun(f.name, f.retC, f.args, transform(f.body))),
        transform(body))

    case H.LetC(cnts, body) =>
      L.LetC(
        cnts.map(c => L.Cnt(c.name, c.args, transform(c.body))),
        transform(body))

    case H.LetP(name, prim, args, body) =>
      transformLetP(name, prim, args, transform(body))

    case H.AppF(fun, retC, args) =>
      L.AppF(transformAtom(fun), retC, args.map(transformAtom))

    case H.AppC(cnt, args) =>
      L.AppC(cnt, args.map(transformAtom))

    case H.If(prim, args, thenC, elseC) =>
      transformIf(prim, args, thenC, elseC)

    case H.Halt(arg) =>
      tempLetP(CpsVP.ShiftRight, Seq(transformAtom(arg), 1)) { t =>
        L.Halt(t)
      }
  }

  // --- Atom translation ---
  private def transformAtom(atom: H.Atom): L.Atom = atom match {
    case n: Symbol              => n
    case CL3L.IntLit(i)        => (i.toInt << 1) | 1
    case CL3L.CharLit(c)       => (c << 3) | 0x6
    case CL3L.BooleanLit(true) => 26
    case CL3L.BooleanLit(false)=> 10
    case CL3L.UnitLit          => 2
  }

  // --- LetP translation (value primitives) ---
  private def transformLetP(name: Symbol, prim: L3ValuePrimitive,
                            args: Seq[H.Atom], body: L.Tree): L.Tree = {
    val lArgs = args.map(transformAtom)

    prim match {
      // ---- Arithmetic ----

      case L3VP.IntAdd =>
        // (2n+1) + (2m+1) = 2(n+m) + 2, but we want 2(n+m) + 1
        // So: add then subtract 1
        tempLetP(CpsVP.Add, Seq(lArgs(0), lArgs(1))) { t =>
          L.LetP(name, CpsVP.Sub, Seq(t, 1), body)
        }

      case L3VP.IntSub =>
        // (2n+1) - (2m+1) = 2(n-m), but we want 2(n-m) + 1
        // So: subtract then add 1
        tempLetP(CpsVP.Sub, Seq(lArgs(0), lArgs(1))) { t =>
          L.LetP(name, CpsVP.Add, Seq(t, 1), body)
        }

      case L3VP.IntMul =>
        // (n-1) * (m>>1) + 1 where n=2n+1, m=2m+1
        // (2n+1-1) * ((2m+1)>>1) + 1 = 2n * m + 1
        tempLetP(CpsVP.Sub, Seq(lArgs(0), 1)) { t1 =>
          tempLetP(CpsVP.ShiftRight, Seq(lArgs(1), 1)) { t2 =>
            tempLetP(CpsVP.Mul, Seq(t1, t2)) { t3 =>
              L.LetP(name, CpsVP.Add, Seq(t3, 1), body)
            }
          }
        }

      case L3VP.IntDiv =>
        // Untag both, divide, re-tag: ((n>>1) / (m>>1)) << 1 | 1
        tempLetP(CpsVP.ShiftRight, Seq(lArgs(0), 1)) { t1 =>
          tempLetP(CpsVP.ShiftRight, Seq(lArgs(1), 1)) { t2 =>
            tempLetP(CpsVP.Div, Seq(t1, t2)) { t3 =>
              tempLetP(CpsVP.ShiftLeft, Seq(t3, 1)) { t4 =>
                L.LetP(name, CpsVP.Or, Seq(t4, 1), body)
              }
            }
          }
        }

      case L3VP.IntMod =>
        // Untag both, mod, re-tag: ((n>>1) % (m>>1)) << 1 | 1
        tempLetP(CpsVP.ShiftRight, Seq(lArgs(0), 1)) { t1 =>
          tempLetP(CpsVP.ShiftRight, Seq(lArgs(1), 1)) { t2 =>
            tempLetP(CpsVP.Mod, Seq(t1, t2)) { t3 =>
              tempLetP(CpsVP.ShiftLeft, Seq(t3, 1)) { t4 =>
                L.LetP(name, CpsVP.Or, Seq(t4, 1), body)
              }
            }
          }
        }

      case L3VP.IntShiftLeft =>
        // Untag both, shift, re-tag
        tempLetP(CpsVP.ShiftRight, Seq(lArgs(0), 1)) { t1 =>
          tempLetP(CpsVP.ShiftRight, Seq(lArgs(1), 1)) { t2 =>
            tempLetP(CpsVP.ShiftLeft, Seq(t1, t2)) { t3 =>
              tempLetP(CpsVP.ShiftLeft, Seq(t3, 1)) { t4 =>
                L.LetP(name, CpsVP.Or, Seq(t4, 1), body)
              }
            }
          }
        }

      case L3VP.IntShiftRight =>
        // Untag both, shift, re-tag
        tempLetP(CpsVP.ShiftRight, Seq(lArgs(0), 1)) { t1 =>
          tempLetP(CpsVP.ShiftRight, Seq(lArgs(1), 1)) { t2 =>
            tempLetP(CpsVP.ShiftRight, Seq(t1, t2)) { t3 =>
              tempLetP(CpsVP.ShiftLeft, Seq(t3, 1)) { t4 =>
                L.LetP(name, CpsVP.Or, Seq(t4, 1), body)
              }
            }
          }
        }

      case L3VP.IntBitwiseAnd =>
        // AND preserves the tag bit (1 & 1 = 1)
        L.LetP(name, CpsVP.And, Seq(lArgs(0), lArgs(1)), body)

      case L3VP.IntBitwiseOr =>
        // OR preserves the tag bit (1 | 1 = 1)
        L.LetP(name, CpsVP.Or, Seq(lArgs(0), lArgs(1)), body)

      case L3VP.IntBitwiseXOr =>
        // XOR clears the tag bit (1 ^ 1 = 0), so fix it back
        tempLetP(CpsVP.XOr, Seq(lArgs(0), lArgs(1))) { t =>
          L.LetP(name, CpsVP.Or, Seq(t, 1), body)
        }

      // ---- Character conversion ----

      case L3VP.IntToChar =>
        // Tagged int: 2i+1. Tagged char: (i<<3)|6.
        // (⟦n⟧ << 2) | 2 = (2i+1)<<2 | 2 = 8i+4 | 2 = 8i+6 = (i<<3)|6
        tempLetP(CpsVP.ShiftLeft, Seq(lArgs(0), 2)) { t =>
          L.LetP(name, CpsVP.Or, Seq(t, 2), body)
        }

      case L3VP.CharToInt =>
        // Tagged char: (c<<3)|6. Tagged int: (c<<1)|1.
        // (⟦c⟧ >> 2) | 1 = ((c<<3)|6)>>2 | 1 = (c<<1)|1
        tempLetP(CpsVP.ShiftRight, Seq(lArgs(0), 2)) { t =>
          L.LetP(name, CpsVP.Or, Seq(t, 1), body)
        }

      // ---- I/O ----

      case L3VP.ByteRead =>
        // Read raw byte, then tag as integer: (byte << 1) | 1
        tempLetP(CpsVP.ByteRead, Seq()) { t =>
          tempLetP(CpsVP.ShiftLeft, Seq(t, 1)) { t2 =>
            L.LetP(name, CpsVP.Or, Seq(t2, 1), body)
          }
        }

      case L3VP.ByteWrite =>
        // Untag the integer, write byte, result is unit (2)
        tempLetP(CpsVP.ShiftRight, Seq(lArgs(0), 1)) { t =>
          tempLetP(CpsVP.ByteWrite, Seq(t)) { _ =>
            L.LetP(name, CpsVP.Id, Seq(2), body)
          }
        }

      // ---- Block operations ----

      case L3VP.BlockAlloc =>
        // args(0) = tag (tagged int), args(1) = size (tagged int)
        // Untag both, then allocate
        tempLetP(CpsVP.ShiftRight, Seq(lArgs(0), 1)) { tag =>
          tempLetP(CpsVP.ShiftRight, Seq(lArgs(1), 1)) { size =>
            L.LetP(name, CpsVP.BlockAlloc, Seq(tag, size), body)
          }
        }

      case L3VP.BlockTag =>
        // Get raw tag, then tag as integer: (tag << 1) | 1
        tempLetP(CpsVP.BlockTag, Seq(lArgs(0))) { t =>
          tempLetP(CpsVP.ShiftLeft, Seq(t, 1)) { t2 =>
            L.LetP(name, CpsVP.Or, Seq(t2, 1), body)
          }
        }

      case L3VP.BlockLength =>
        // Get raw length, then tag as integer: (len << 1) | 1
        tempLetP(CpsVP.BlockLength, Seq(lArgs(0))) { t =>
          tempLetP(CpsVP.ShiftLeft, Seq(t, 1)) { t2 =>
            L.LetP(name, CpsVP.Or, Seq(t2, 1), body)
          }
        }

      case L3VP.BlockGet =>
        // Untag the index, get value (values in blocks are already tagged)
        tempLetP(CpsVP.ShiftRight, Seq(lArgs(1), 1)) { idx =>
          L.LetP(name, CpsVP.BlockGet, Seq(lArgs(0), idx), body)
        }

      case L3VP.BlockSet =>
        // Untag the index, set value, result is unit (2)
        tempLetP(CpsVP.ShiftRight, Seq(lArgs(1), 1)) { idx =>
          tempLetP(CpsVP.BlockSet, Seq(lArgs(0), idx, lArgs(2))) { _ =>
            L.LetP(name, CpsVP.Id, Seq(2), body)
          }
        }

      // ---- Identity ----

      case L3VP.Id =>
        L.LetP(name, CpsVP.Id, Seq(lArgs(0)), body)
    }
  }

  // --- If translation (test primitives) ---
  private def transformIf(prim: L3TestPrimitive, args: Seq[H.Atom],
                          thenC: Symbol, elseC: Symbol): L.Tree = {
    val lArgs = args.map(transformAtom)

    prim match {
      case L3TP.IntLt =>
        // Tagged ints preserve order: 2n+1 < 2m+1 iff n < m
        L.If(CpsTp.Lt, Seq(lArgs(0), lArgs(1)), thenC, elseC)

      case L3TP.IntLe =>
        L.If(CpsTp.Le, Seq(lArgs(0), lArgs(1)), thenC, elseC)

      case L3TP.Eq =>
        // Equality on tagged values works directly
        L.If(CpsTp.Eq, Seq(lArgs(0), lArgs(1)), thenC, elseC)

      case L3TP.IntP =>
        // Integer tag: LSB = 1. Check (x & 1) == 1
        tempLetP(CpsVP.And, Seq(lArgs(0), 1)) { t =>
          L.If(CpsTp.Eq, Seq(t, 1), thenC, elseC)
        }

      case L3TP.CharP =>
        // Char tag: last 3 bits = 110. Check (x & 7) == 6
        tempLetP(CpsVP.And, Seq(lArgs(0), 7)) { t =>
          L.If(CpsTp.Eq, Seq(t, 6), thenC, elseC)
        }

      case L3TP.BoolP =>
        // #t=11010, #f=01010. Last 4 bits = 1010. Check (x & 0xF) == 0xA
        tempLetP(CpsVP.And, Seq(lArgs(0), 0xF)) { t =>
          L.If(CpsTp.Eq, Seq(t, 0xA), thenC, elseC)
        }

      case L3TP.UnitP =>
        // Unit = 2. Direct comparison.
        L.If(CpsTp.Eq, Seq(lArgs(0), 2), thenC, elseC)

      case L3TP.BlockP =>
        // Block pointers have last 2 bits = 00. Check (x & 3) == 0
        tempLetP(CpsVP.And, Seq(lArgs(0), 3)) { t =>
          L.If(CpsTp.Eq, Seq(t, 0), thenC, elseC)
        }
    }
  }
}
