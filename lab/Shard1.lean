import Pins.Tests_AnchorsCmp
import Pins.Tests_AnchorsEvexFp
import Pins.Tests_AnchorsVexSilU
import Pins.Tests_AnchorsEvexPerm
import Pins.Tests_AnchorsSimd
import Pins.Tests_AnchorsVexSilK
import Pins.Tests_AnchorsKmov
import Pins.Tests_AnchorsVexSilAC
import Pins.Tests_AnchorsVex
import Pins.Tests_VectorRuns
import Moved.Drive
unsafe def main (args : List String) : IO UInt32 := Moved.drivePins [("Tests.AnchorsCmp", T_Tests_AnchorsCmp), ("Tests.AnchorsEvexFp", T_Tests_AnchorsEvexFp), ("Tests.AnchorsVexSilU", T_Tests_AnchorsVexSilU), ("Tests.AnchorsEvexPerm", T_Tests_AnchorsEvexPerm), ("Tests.AnchorsSimd", T_Tests_AnchorsSimd), ("Tests.AnchorsVexSilK", T_Tests_AnchorsVexSilK), ("Tests.AnchorsKmov", T_Tests_AnchorsKmov), ("Tests.AnchorsVexSilAC", T_Tests_AnchorsVexSilAC), ("Tests.AnchorsVex", T_Tests_AnchorsVex), ("Tests.VectorRuns", T_Tests_VectorRuns)] Mv.siteRows args
