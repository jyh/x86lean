import Pins.Tests_AnchorsEvexDown
import Pins.Tests_AnchorsEvexKm
import Pins.Tests_AnchorsEvexTernlog
import Pins.Tests_AnchorsEvexMov
import Pins.Tests_AnchorsVexSilJ
import Pins.Tests_AnchorsVexSilE
import Pins.Tests_AnchorsSimdD
import Pins.Tests_AnchorsVexSilX
import Pins.Tests_AnchorsVexSilW
import Pins.Tests_AnchorsVexSilF
import Pins.Tests_LogicMemRel
import Pins.Tests_EvexFpFrame
import Moved.Drive
unsafe def main (args : List String) : IO UInt32 := Moved.drivePins [("Tests.AnchorsEvexDown", T_Tests_AnchorsEvexDown), ("Tests.AnchorsEvexKm", T_Tests_AnchorsEvexKm), ("Tests.AnchorsEvexTernlog", T_Tests_AnchorsEvexTernlog), ("Tests.AnchorsEvexMov", T_Tests_AnchorsEvexMov), ("Tests.AnchorsVexSilJ", T_Tests_AnchorsVexSilJ), ("Tests.AnchorsVexSilE", T_Tests_AnchorsVexSilE), ("Tests.AnchorsSimdD", T_Tests_AnchorsSimdD), ("Tests.AnchorsVexSilX", T_Tests_AnchorsVexSilX), ("Tests.AnchorsVexSilW", T_Tests_AnchorsVexSilW), ("Tests.AnchorsVexSilF", T_Tests_AnchorsVexSilF), ("Tests.LogicMemRel", T_Tests_LogicMemRel), ("Tests.EvexFpFrame", T_Tests_EvexFpFrame)] Mv.siteRows args
