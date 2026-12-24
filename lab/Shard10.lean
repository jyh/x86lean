import Pins.Tests_AnchorsEvexPerm2
import Pins.Tests_AnchorsEvexRs
import Pins.Tests_AnchorsKlogic
import Pins.Tests_AnchorsVexSilG
import Pins.Tests_AnchorsVexSilH
import Pins.Tests_AnchorsEvexMovA
import Pins.Tests_AnchorsEvexQmul
import Pins.Tests_AnchorsPcmp
import Pins.Tests_AnchorsSimdE
import Pins.Tests_AnchorsMmxSilE
import Pins.Tests_AnchorsSimdF
import Moved.Drive
unsafe def main (args : List String) : IO UInt32 := Moved.drivePins [("Tests.AnchorsEvexPerm2", T_Tests_AnchorsEvexPerm2), ("Tests.AnchorsEvexRs", T_Tests_AnchorsEvexRs), ("Tests.AnchorsKlogic", T_Tests_AnchorsKlogic), ("Tests.AnchorsVexSilG", T_Tests_AnchorsVexSilG), ("Tests.AnchorsVexSilH", T_Tests_AnchorsVexSilH), ("Tests.AnchorsEvexMovA", T_Tests_AnchorsEvexMovA), ("Tests.AnchorsEvexQmul", T_Tests_AnchorsEvexQmul), ("Tests.AnchorsPcmp", T_Tests_AnchorsPcmp), ("Tests.AnchorsSimdE", T_Tests_AnchorsSimdE), ("Tests.AnchorsMmxSilE", T_Tests_AnchorsMmxSilE), ("Tests.AnchorsSimdF", T_Tests_AnchorsSimdF)] Mv.siteRows args
