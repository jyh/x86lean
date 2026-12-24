import Pins.Tests_Anchors
import Pins.Tests_AnchorsEvexC4
import Pins.Tests_AnchorsTail
import Pins.Tests_AnchorsCvt
import Pins.Tests_AnchorsVexSilY
import Pins.Tests_AnchorsEvexGather
import Pins.Tests_AnchorsBound
import Pins.Tests_AnchorsVexSilQ
import Pins.Tests_AnchorsGather
import Pins.Tests_AnchorsVex
import Pins.Tests_VectorRuns
import Pins.Tests_CoverageVex256
import Moved.Drive
unsafe def main (args : List String) : IO UInt32 := Moved.drivePins [("Tests.Anchors", T_Tests_Anchors), ("Tests.AnchorsEvexC4", T_Tests_AnchorsEvexC4), ("Tests.AnchorsTail", T_Tests_AnchorsTail), ("Tests.AnchorsCvt", T_Tests_AnchorsCvt), ("Tests.AnchorsVexSilY", T_Tests_AnchorsVexSilY), ("Tests.AnchorsEvexGather", T_Tests_AnchorsEvexGather), ("Tests.AnchorsBound", T_Tests_AnchorsBound), ("Tests.AnchorsVexSilQ", T_Tests_AnchorsVexSilQ), ("Tests.AnchorsGather", T_Tests_AnchorsGather), ("Tests.AnchorsVex", T_Tests_AnchorsVex), ("Tests.VectorRuns", T_Tests_VectorRuns), ("Tests.CoverageVex256", T_Tests_CoverageVex256)] Mv.siteRows args
