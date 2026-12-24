import Pins.Tests_Anchors
import Pins.Tests_AnchorsBmi
import Pins.Tests_AnchorsMmxSilD
import Pins.Tests_AnchorsTail
import Pins.Tests_AnchorsEvexSd
import Pins.Tests_AnchorsEvexRs
import Pins.Tests_AnchorsFma
import Pins.Tests_AnchorsEvexBound
import Pins.Tests_AnchorsBound
import Pins.Tests_AnchorsKcmp
import Pins.Tests_AnchorsPcmp
import Pins.Tests_Nonvacuity
import Moved.Drive
unsafe def main (args : List String) : IO UInt32 := Moved.drivePins [("Tests.Anchors", T_Tests_Anchors), ("Tests.AnchorsBmi", T_Tests_AnchorsBmi), ("Tests.AnchorsMmxSilD", T_Tests_AnchorsMmxSilD), ("Tests.AnchorsTail", T_Tests_AnchorsTail), ("Tests.AnchorsEvexSd", T_Tests_AnchorsEvexSd), ("Tests.AnchorsEvexRs", T_Tests_AnchorsEvexRs), ("Tests.AnchorsFma", T_Tests_AnchorsFma), ("Tests.AnchorsEvexBound", T_Tests_AnchorsEvexBound), ("Tests.AnchorsBound", T_Tests_AnchorsBound), ("Tests.AnchorsKcmp", T_Tests_AnchorsKcmp), ("Tests.AnchorsPcmp", T_Tests_AnchorsPcmp), ("Tests.Nonvacuity", T_Tests_Nonvacuity)] Mv.siteRows args
