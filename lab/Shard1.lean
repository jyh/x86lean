import Pins.Tests_AnchorsCmp
import Pins.Tests_AnchorsEvexFp
import Pins.Tests_AnchorsEvexBound
import Pins.Tests_AnchorsEvexRnd
import Pins.Tests_AnchorsVexSilV
import Pins.Tests_AnchorsVexSilT
import Pins.Tests_AnchorsStops
import Pins.Tests_AnchorsMmxSil
import Pins.Tests_CoverageMmx
import Pins.Tests_CoverageVexMem
import Moved.Drive
unsafe def main (args : List String) : IO UInt32 := Moved.drivePins [("Tests.AnchorsCmp", T_Tests_AnchorsCmp), ("Tests.AnchorsEvexFp", T_Tests_AnchorsEvexFp), ("Tests.AnchorsEvexBound", T_Tests_AnchorsEvexBound), ("Tests.AnchorsEvexRnd", T_Tests_AnchorsEvexRnd), ("Tests.AnchorsVexSilV", T_Tests_AnchorsVexSilV), ("Tests.AnchorsVexSilT", T_Tests_AnchorsVexSilT), ("Tests.AnchorsStops", T_Tests_AnchorsStops), ("Tests.AnchorsMmxSil", T_Tests_AnchorsMmxSil), ("Tests.CoverageMmx", T_Tests_CoverageMmx), ("Tests.CoverageVexMem", T_Tests_CoverageVexMem)] Mv.siteRows args
