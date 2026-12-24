import Pins.Tests_Anchors
import Pins.Tests_AnchorsEvexC4
import Pins.Tests_AnchorsTail
import Pins.Tests_AnchorsEvexEr
import Pins.Tests_AnchorsEvexBound
import Pins.Tests_AnchorsKstore
import Pins.Tests_AnchorsShuf
import Pins.Tests_AnchorsVexSilQ
import Pins.Tests_AnchorsStops
import Pins.Tests_AnchorsMmxSilE
import Pins.Tests_LogicRead
import Pins.Tests_CoverageVexMem
import Moved.Drive
unsafe def main (args : List String) : IO UInt32 := Moved.drivePins [("Tests.Anchors", T_Tests_Anchors), ("Tests.AnchorsEvexC4", T_Tests_AnchorsEvexC4), ("Tests.AnchorsTail", T_Tests_AnchorsTail), ("Tests.AnchorsEvexEr", T_Tests_AnchorsEvexEr), ("Tests.AnchorsEvexBound", T_Tests_AnchorsEvexBound), ("Tests.AnchorsKstore", T_Tests_AnchorsKstore), ("Tests.AnchorsShuf", T_Tests_AnchorsShuf), ("Tests.AnchorsVexSilQ", T_Tests_AnchorsVexSilQ), ("Tests.AnchorsStops", T_Tests_AnchorsStops), ("Tests.AnchorsMmxSilE", T_Tests_AnchorsMmxSilE), ("Tests.LogicRead", T_Tests_LogicRead), ("Tests.CoverageVexMem", T_Tests_CoverageVexMem)] Mv.siteRows args
