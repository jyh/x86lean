import Pins.Tests_AnchorsFma
import Pins.Tests_AnchorsEvexShuf
import Pins.Tests_AnchorsEvexB
import Pins.Yesterday_AnchorsCvt
import Pins.Tests_Nonvacuity
import Pins.Tests_AnchorsKsel
import Pins.Tests_AnchorsEvexMovB
import Pins.Tests_AnchorsEvexCd
import Pins.Tests_AnchorsSimdB
import Pins.Tests_AnchorsVexSilS
import Pins.Tests_CoverageVexMov
import Moved.Drive
unsafe def main (args : List String) : IO UInt32 := Moved.drivePins [("Tests.AnchorsFma", T_Tests_AnchorsFma), ("Tests.AnchorsEvexShuf", T_Tests_AnchorsEvexShuf), ("Tests.AnchorsEvexB", T_Tests_AnchorsEvexB), ("Yesterday.AnchorsCvt", T_Yesterday_AnchorsCvt), ("Tests.Nonvacuity", T_Tests_Nonvacuity), ("Tests.AnchorsKsel", T_Tests_AnchorsKsel), ("Tests.AnchorsEvexMovB", T_Tests_AnchorsEvexMovB), ("Tests.AnchorsEvexCd", T_Tests_AnchorsEvexCd), ("Tests.AnchorsSimdB", T_Tests_AnchorsSimdB), ("Tests.AnchorsVexSilS", T_Tests_AnchorsVexSilS), ("Tests.CoverageVexMov", T_Tests_CoverageVexMov)] Mv.siteRows args
