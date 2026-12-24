import Pins.Tests_Coverage
import Pins.Tests_AnchorsEvexMm
import Pins.Tests_AnchorsVexSilP
import Pins.Tests_AnchorsEvexKc
import Pins.Tests_AnchorsEvexGf
import Pins.Tests_AnchorsEvexScatter
import Pins.Tests_AnchorsShufN
import Pins.Tests_AnchorsEvexCd
import Pins.Tests_AnchorsSha
import Pins.Tests_TheoremsUsed
import Pins.Tests_AnchorsMmxSilC
import Moved.Drive
unsafe def main (args : List String) : IO UInt32 := Moved.drivePins [("Tests.Coverage", T_Tests_Coverage), ("Tests.AnchorsEvexMm", T_Tests_AnchorsEvexMm), ("Tests.AnchorsVexSilP", T_Tests_AnchorsVexSilP), ("Tests.AnchorsEvexKc", T_Tests_AnchorsEvexKc), ("Tests.AnchorsEvexGf", T_Tests_AnchorsEvexGf), ("Tests.AnchorsEvexScatter", T_Tests_AnchorsEvexScatter), ("Tests.AnchorsShufN", T_Tests_AnchorsShufN), ("Tests.AnchorsEvexCd", T_Tests_AnchorsEvexCd), ("Tests.AnchorsSha", T_Tests_AnchorsSha), ("Tests.TheoremsUsed", T_Tests_TheoremsUsed), ("Tests.AnchorsMmxSilC", T_Tests_AnchorsMmxSilC)] Mv.siteRows args
