import Pins.Tests_AnchorsEvexA
import Pins.Tests_AnchorsEvexPmovx
import Pins.Tests_AnchorsEvexSd
import Pins.Tests_AnchorsMxcsr
import Pins.Tests_AnchorsEvexKd
import Pins.Tests_AnchorsVexSilAB
import Pins.Tests_AnchorsEvexVnni
import Pins.Tests_AnchorsResid
import Pins.Tests_AnchorsVexSilR
import Pins.Tests_FlagsKept
import Pins.Tests_CoverageVex
import Moved.Drive
unsafe def main (args : List String) : IO UInt32 := Moved.drivePins [("Tests.AnchorsEvexA", T_Tests_AnchorsEvexA), ("Tests.AnchorsEvexPmovx", T_Tests_AnchorsEvexPmovx), ("Tests.AnchorsEvexSd", T_Tests_AnchorsEvexSd), ("Tests.AnchorsMxcsr", T_Tests_AnchorsMxcsr), ("Tests.AnchorsEvexKd", T_Tests_AnchorsEvexKd), ("Tests.AnchorsVexSilAB", T_Tests_AnchorsVexSilAB), ("Tests.AnchorsEvexVnni", T_Tests_AnchorsEvexVnni), ("Tests.AnchorsResid", T_Tests_AnchorsResid), ("Tests.AnchorsVexSilR", T_Tests_AnchorsVexSilR), ("Tests.FlagsKept", T_Tests_FlagsKept), ("Tests.CoverageVex", T_Tests_CoverageVex)] Mv.siteRows args
