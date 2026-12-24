import Pins.Tests_AnchorsEvexA
import Pins.Tests_AnchorsEvexPmovx
import Pins.Tests_AnchorsEvexSd
import Pins.Tests_AnchorsVexSilU
import Pins.Tests_AnchorsEvexPerm
import Pins.Tests_AnchorsSimd
import Pins.Tests_AnchorsVexSilK
import Pins.Tests_AnchorsKmov
import Pins.Tests_AnchorsVexSilAC
import Pins.Tests_AnchorsAesY
import Pins.Tests_LogicKit
import Moved.Drive
unsafe def main (args : List String) : IO UInt32 := Moved.drivePins [("Tests.AnchorsEvexA", T_Tests_AnchorsEvexA), ("Tests.AnchorsEvexPmovx", T_Tests_AnchorsEvexPmovx), ("Tests.AnchorsEvexSd", T_Tests_AnchorsEvexSd), ("Tests.AnchorsVexSilU", T_Tests_AnchorsVexSilU), ("Tests.AnchorsEvexPerm", T_Tests_AnchorsEvexPerm), ("Tests.AnchorsSimd", T_Tests_AnchorsSimd), ("Tests.AnchorsVexSilK", T_Tests_AnchorsVexSilK), ("Tests.AnchorsKmov", T_Tests_AnchorsKmov), ("Tests.AnchorsVexSilAC", T_Tests_AnchorsVexSilAC), ("Tests.AnchorsAesY", T_Tests_AnchorsAesY), ("Tests.LogicKit", T_Tests_LogicKit)] Mv.siteRows args
