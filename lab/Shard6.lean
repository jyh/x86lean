import Pins.Tests_AnchorsEvexVbmi2
import Pins.Tests_AnchorsKcmp
import Pins.Tests_AnchorsEvexBcast
import Pins.Tests_AnchorsEvexEr
import Pins.Tests_Nonvacuity
import Pins.Tests_AnchorsKsel
import Pins.Tests_AnchorsVexSilM
import Pins.Tests_AnchorsVexSilL
import Pins.Tests_AnchorsVexSilAA
import Pins.Tests_AnchorsVexSilS
import Pins.Tests_AnchorsMmxSilD
import Moved.Drive
unsafe def main (args : List String) : IO UInt32 := Moved.drivePins [("Tests.AnchorsEvexVbmi2", T_Tests_AnchorsEvexVbmi2), ("Tests.AnchorsKcmp", T_Tests_AnchorsKcmp), ("Tests.AnchorsEvexBcast", T_Tests_AnchorsEvexBcast), ("Tests.AnchorsEvexEr", T_Tests_AnchorsEvexEr), ("Tests.Nonvacuity", T_Tests_Nonvacuity), ("Tests.AnchorsKsel", T_Tests_AnchorsKsel), ("Tests.AnchorsVexSilM", T_Tests_AnchorsVexSilM), ("Tests.AnchorsVexSilL", T_Tests_AnchorsVexSilL), ("Tests.AnchorsVexSilAA", T_Tests_AnchorsVexSilAA), ("Tests.AnchorsVexSilS", T_Tests_AnchorsVexSilS), ("Tests.AnchorsMmxSilD", T_Tests_AnchorsMmxSilD)] Mv.siteRows args
