/-
# Tests — the whole P0 test tree

`lake build Tests` builds every check in this repository that the KERNEL can
make: the SDM anchors, the nonvacuity obligations, and the coverage-table
consistency theorems.  What it cannot make is the differential comparison
against another model; that is `lake exe x86lean-diff` and the ACL2 side.
-/
import Tests.Anchors
import Tests.AnchorsMmxSil
import Tests.AnchorsMmxSilB
import Tests.AnchorsMmxSilC
import Tests.AnchorsMmxSilD
import Tests.AnchorsMmxSilE
import Tests.AnchorsMmxSilF
import Tests.AnchorsBmi
import Tests.AnchorsShuf
import Tests.AnchorsShufM
import Tests.AnchorsShufN
import Tests.AnchorsSimd
import Tests.AnchorsSimdB
import Tests.AnchorsSimdD
import Tests.AnchorsSimdE
import Tests.AnchorsSimdF
import Tests.AnchorsSha
import Tests.AnchorsAes
import Tests.AnchorsAesY
import Tests.AnchorsBound
import Tests.AnchorsVexSil
import Tests.AnchorsVexSilB
import Tests.AnchorsVexSilC
import Tests.AnchorsVexSilE
import Tests.AnchorsVexSilF
import Tests.AnchorsVexSilG
import Tests.AnchorsVexSilH
import Tests.AnchorsVexSilI
import Tests.AnchorsVexSilJ
import Tests.AnchorsVexSilK
import Tests.AnchorsVexSilL
import Tests.AnchorsVexSilM
import Tests.AnchorsVexSilN
import Tests.AnchorsVexSilR
import Tests.AnchorsVexSilS
import Tests.AnchorsVexSilT
import Tests.AnchorsVexSilU
import Tests.AnchorsVexSilV
import Tests.AnchorsVexSilW
import Tests.AnchorsVexSilX
import Tests.AnchorsVexSilY
import Tests.AnchorsVexSilZ
import Tests.AnchorsVexSilAA
import Tests.AnchorsVexSilAB
import Tests.AnchorsVexSilAC
import Tests.AnchorsMxcsr
import Tests.AnchorsMovmsk
import Tests.AnchorsVexFp
import Tests.AnchorsFma
import Tests.AnchorsCmp
import Tests.AnchorsCvt
import Tests.AnchorsMmxMov
import Tests.AnchorsResid
import Tests.AnchorsResFp
import Tests.AnchorsPcmp
import Tests.AnchorsGather
import Tests.AnchorsEvexMov
import Tests.AnchorsEvexB
import Tests.AnchorsEvexA
import Tests.AnchorsEvexShift
import Tests.AnchorsTail
import Tests.AnchorsVexSilO
import Tests.AnchorsVexSilP
import Tests.AnchorsVexSilQ
import Tests.AnchorsVex
import Tests.Nonvacuity
import Tests.Vectors
import Tests.Coverage
import Tests.CoverageVex
import Tests.CoverageVex256
import Tests.CoverageVexMem
import Tests.CoverageVexMov
import Tests.CoverageMmx
import Tests.AnchorsVexSilD
import Tests.Program
import Tests.Logic
import Tests.LogicLoop
import Tests.LogicKit
import Tests.LogicRead
import Tests.LogicMemRel
