import Pins.Tests_Coverage
import Pins.Tests_AnchorsEvexMm
import Pins.Tests_AnchorsVexSilP
import Pins.Tests_AnchorsCvt
import Pins.Tests_AnchorsVexSilY
import Pins.Tests_AnchorsEvexRnd
import Pins.Tests_AnchorsVexSilV
import Pins.Tests_AnchorsPcmp
import Pins.Tests_AnchorsMmxSilB
import Pins.Tests_AnchorsVexSilF
import Pins.Tests_AnchorsMmxSilF
import Moved.Drive
unsafe def main (args : List String) : IO UInt32 := Moved.drivePins [("Tests.Coverage", T_Tests_Coverage), ("Tests.AnchorsEvexMm", T_Tests_AnchorsEvexMm), ("Tests.AnchorsVexSilP", T_Tests_AnchorsVexSilP), ("Tests.AnchorsCvt", T_Tests_AnchorsCvt), ("Tests.AnchorsVexSilY", T_Tests_AnchorsVexSilY), ("Tests.AnchorsEvexRnd", T_Tests_AnchorsEvexRnd), ("Tests.AnchorsVexSilV", T_Tests_AnchorsVexSilV), ("Tests.AnchorsPcmp", T_Tests_AnchorsPcmp), ("Tests.AnchorsMmxSilB", T_Tests_AnchorsMmxSilB), ("Tests.AnchorsVexSilF", T_Tests_AnchorsVexSilF), ("Tests.AnchorsMmxSilF", T_Tests_AnchorsMmxSilF)] Mv.siteRows args
