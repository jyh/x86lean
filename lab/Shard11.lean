import Pins.Tests_AnchorsEvexShift
import Pins.Tests_AnchorsEvexShrot
import Pins.Tests_AnchorsBmi
import Pins.Tests_AnchorsVexSilN
import Pins.Tests_Program
import Pins.Tests_AnchorsVexSilAB
import Pins.Tests_AnchorsVexFp
import Pins.Tests_AnchorsResid
import Pins.Tests_AnchorsMmxSilB
import Pins.Tests_AnchorsVexSilB
import Pins.Tests_CoverageVexMov
import Moved.Drive
unsafe def main (args : List String) : IO UInt32 := Moved.drivePins [("Tests.AnchorsEvexShift", T_Tests_AnchorsEvexShift), ("Tests.AnchorsEvexShrot", T_Tests_AnchorsEvexShrot), ("Tests.AnchorsBmi", T_Tests_AnchorsBmi), ("Tests.AnchorsVexSilN", T_Tests_AnchorsVexSilN), ("Tests.Program", T_Tests_Program), ("Tests.AnchorsVexSilAB", T_Tests_AnchorsVexSilAB), ("Tests.AnchorsVexFp", T_Tests_AnchorsVexFp), ("Tests.AnchorsResid", T_Tests_AnchorsResid), ("Tests.AnchorsMmxSilB", T_Tests_AnchorsMmxSilB), ("Tests.AnchorsVexSilB", T_Tests_AnchorsVexSilB), ("Tests.CoverageVexMov", T_Tests_CoverageVexMov)] Mv.siteRows args
