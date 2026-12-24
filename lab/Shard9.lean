import Pins.Tests_AnchorsEvexFma
import Pins.Tests_AnchorsEvexKb
import Pins.Tests_AnchorsEvexFk
import Pins.Tests_AnchorsEvexBcst
import Pins.Tests_AnchorsEvexMd
import Pins.Tests_AnchorsEvexGather
import Pins.Tests_AnchorsVexSilM
import Pins.Tests_AnchorsVexSilL
import Pins.Tests_AnchorsGather
import Pins.Tests_TheoremsUsed
import Pins.Tests_LogicKit
import Pins.Tests_CoverageVex256
import Moved.Drive
unsafe def main (args : List String) : IO UInt32 := Moved.drivePins [("Tests.AnchorsEvexFma", T_Tests_AnchorsEvexFma), ("Tests.AnchorsEvexKb", T_Tests_AnchorsEvexKb), ("Tests.AnchorsEvexFk", T_Tests_AnchorsEvexFk), ("Tests.AnchorsEvexBcst", T_Tests_AnchorsEvexBcst), ("Tests.AnchorsEvexMd", T_Tests_AnchorsEvexMd), ("Tests.AnchorsEvexGather", T_Tests_AnchorsEvexGather), ("Tests.AnchorsVexSilM", T_Tests_AnchorsVexSilM), ("Tests.AnchorsVexSilL", T_Tests_AnchorsVexSilL), ("Tests.AnchorsGather", T_Tests_AnchorsGather), ("Tests.TheoremsUsed", T_Tests_TheoremsUsed), ("Tests.LogicKit", T_Tests_LogicKit), ("Tests.CoverageVex256", T_Tests_CoverageVex256)] Mv.siteRows args
