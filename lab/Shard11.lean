import Pins.Tests_AnchorsEvexShift
import Pins.Tests_AnchorsEvexShrot
import Pins.Tests_AnchorsBmi
import Pins.Tests_AnchorsBitstr
import Pins.Tests_AnchorsEvexSae
import Pins.Tests_AnchorsAes
import Pins.Tests_AnchorsShufN
import Pins.Tests_AnchorsVexSilX
import Pins.Tests_AnchorsSimdE
import Pins.Tests_AnchorsVexSilB
import Pins.Tests_AnchorsSimdF
import Moved.Drive
unsafe def main (args : List String) : IO UInt32 := Moved.drivePins [("Tests.AnchorsEvexShift", T_Tests_AnchorsEvexShift), ("Tests.AnchorsEvexShrot", T_Tests_AnchorsEvexShrot), ("Tests.AnchorsBmi", T_Tests_AnchorsBmi), ("Tests.AnchorsBitstr", T_Tests_AnchorsBitstr), ("Tests.AnchorsEvexSae", T_Tests_AnchorsEvexSae), ("Tests.AnchorsAes", T_Tests_AnchorsAes), ("Tests.AnchorsShufN", T_Tests_AnchorsShufN), ("Tests.AnchorsVexSilX", T_Tests_AnchorsVexSilX), ("Tests.AnchorsSimdE", T_Tests_AnchorsSimdE), ("Tests.AnchorsVexSilB", T_Tests_AnchorsVexSilB), ("Tests.AnchorsSimdF", T_Tests_AnchorsSimdF)] Mv.siteRows args
