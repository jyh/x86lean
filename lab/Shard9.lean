import Pins.Tests_AnchorsEvexFma
import Pins.Tests_AnchorsEvexKb
import Pins.Tests_AnchorsEvexFk
import Pins.Tests_AnchorsEvexBcst
import Pins.Tests_AnchorsEvexAlign
import Pins.Tests_AnchorsVexSilZ
import Pins.Tests_AnchorsShuf
import Pins.Tests_AnchorsVexSilD
import Pins.Tests_AnchorsResFp
import Pins.Tests_LogicLoop
import Pins.Tests_CoverageVex
import Moved.Drive
unsafe def main (args : List String) : IO UInt32 := Moved.drivePins [("Tests.AnchorsEvexFma", T_Tests_AnchorsEvexFma), ("Tests.AnchorsEvexKb", T_Tests_AnchorsEvexKb), ("Tests.AnchorsEvexFk", T_Tests_AnchorsEvexFk), ("Tests.AnchorsEvexBcst", T_Tests_AnchorsEvexBcst), ("Tests.AnchorsEvexAlign", T_Tests_AnchorsEvexAlign), ("Tests.AnchorsVexSilZ", T_Tests_AnchorsVexSilZ), ("Tests.AnchorsShuf", T_Tests_AnchorsShuf), ("Tests.AnchorsVexSilD", T_Tests_AnchorsVexSilD), ("Tests.AnchorsResFp", T_Tests_AnchorsResFp), ("Tests.LogicLoop", T_Tests_LogicLoop), ("Tests.CoverageVex", T_Tests_CoverageVex)] Mv.siteRows args
