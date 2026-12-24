import Pins.Tests_AnchorsEvexDown
import Pins.Tests_AnchorsKcmp
import Pins.Tests_AnchorsEvexBcast
import Pins.Tests_AnchorsEvexKc
import Pins.Tests_AnchorsEvexAlign
import Pins.Tests_AnchorsVexSilZ
import Pins.Tests_AnchorsBound
import Pins.Tests_AlignProbeTheorems
import Pins.Tests_AnchorsVexSilAA
import Pins.Tests_AnchorsMmxSil
import Pins.Tests_AnchorsMmxSilD
import Moved.Drive
unsafe def main (args : List String) : IO UInt32 := Moved.drivePins [("Tests.AnchorsEvexDown", T_Tests_AnchorsEvexDown), ("Tests.AnchorsKcmp", T_Tests_AnchorsKcmp), ("Tests.AnchorsEvexBcast", T_Tests_AnchorsEvexBcast), ("Tests.AnchorsEvexKc", T_Tests_AnchorsEvexKc), ("Tests.AnchorsEvexAlign", T_Tests_AnchorsEvexAlign), ("Tests.AnchorsVexSilZ", T_Tests_AnchorsVexSilZ), ("Tests.AnchorsBound", T_Tests_AnchorsBound), ("Tests.AlignProbeTheorems", T_Tests_AlignProbeTheorems), ("Tests.AnchorsVexSilAA", T_Tests_AnchorsVexSilAA), ("Tests.AnchorsMmxSil", T_Tests_AnchorsMmxSil), ("Tests.AnchorsMmxSilD", T_Tests_AnchorsMmxSilD)] Mv.siteRows args
