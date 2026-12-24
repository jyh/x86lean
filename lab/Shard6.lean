import Pins.Tests_AnchorsEvexVbmi2
import Pins.Tests_AnchorsEvexKm
import Pins.Tests_AnchorsEvexTernlog
import Pins.Tests_AnchorsEvexMov
import Pins.Tests_AnchorsEvexGf
import Pins.Tests_AnchorsEvexScatter
import Pins.Tests_AnchorsSimdD
import Pins.Tests_AnchorsVexSilD
import Pins.Tests_AnchorsResFp
import Pins.Tests_LogicLoop
import Pins.Tests_AnchorsMmxMov
import Pins.Tests_EvexFpFrame
import Moved.Drive
unsafe def main (args : List String) : IO UInt32 := Moved.drivePins [("Tests.AnchorsEvexVbmi2", T_Tests_AnchorsEvexVbmi2), ("Tests.AnchorsEvexKm", T_Tests_AnchorsEvexKm), ("Tests.AnchorsEvexTernlog", T_Tests_AnchorsEvexTernlog), ("Tests.AnchorsEvexMov", T_Tests_AnchorsEvexMov), ("Tests.AnchorsEvexGf", T_Tests_AnchorsEvexGf), ("Tests.AnchorsEvexScatter", T_Tests_AnchorsEvexScatter), ("Tests.AnchorsSimdD", T_Tests_AnchorsSimdD), ("Tests.AnchorsVexSilD", T_Tests_AnchorsVexSilD), ("Tests.AnchorsResFp", T_Tests_AnchorsResFp), ("Tests.LogicLoop", T_Tests_LogicLoop), ("Tests.AnchorsMmxMov", T_Tests_AnchorsMmxMov), ("Tests.EvexFpFrame", T_Tests_EvexFpFrame)] Mv.siteRows args
