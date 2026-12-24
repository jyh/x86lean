import Pins.Tests_AnchorsEvexPerm2
import Pins.Tests_AnchorsEvexRs
import Pins.Tests_AnchorsKlogic
import Pins.Tests_AnchorsVexSilO
import Pins.Tests_AnchorsVexSilH
import Pins.Tests_AnchorsEvexMovA
import Pins.Tests_AnchorsVexSilBM
import Pins.Tests_AnchorsVexSilT
import Pins.Tests_AnchorsMovmsk
import Pins.Tests_Logic
import Pins.Tests_AnchorsMmxSilC
import Moved.Drive
unsafe def main (args : List String) : IO UInt32 := Moved.drivePins [("Tests.AnchorsEvexPerm2", T_Tests_AnchorsEvexPerm2), ("Tests.AnchorsEvexRs", T_Tests_AnchorsEvexRs), ("Tests.AnchorsKlogic", T_Tests_AnchorsKlogic), ("Tests.AnchorsVexSilO", T_Tests_AnchorsVexSilO), ("Tests.AnchorsVexSilH", T_Tests_AnchorsVexSilH), ("Tests.AnchorsEvexMovA", T_Tests_AnchorsEvexMovA), ("Tests.AnchorsVexSilBM", T_Tests_AnchorsVexSilBM), ("Tests.AnchorsVexSilT", T_Tests_AnchorsVexSilT), ("Tests.AnchorsMovmsk", T_Tests_AnchorsMovmsk), ("Tests.Logic", T_Tests_Logic), ("Tests.AnchorsMmxSilC", T_Tests_AnchorsMmxSilC)] Mv.siteRows args
