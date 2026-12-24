import Pins.Tests_Vectors
import Pins.Tests_AnchorsBitstr
import Pins.Tests_AnchorsEvexSae
import Pins.Tests_AnchorsAes
import Pins.Tests_AnchorsEvexMovB
import Pins.Tests_AlignProbeTheorems
import Pins.Tests_AnchorsMovmsk
import Pins.Tests_AnchorsShufM
import Pins.Tests_AnchorsMmxSilF
import Moved.Drive
unsafe def main (args : List String) : IO UInt32 := Moved.drivePins [("Tests.Vectors", T_Tests_Vectors), ("Tests.AnchorsBitstr", T_Tests_AnchorsBitstr), ("Tests.AnchorsEvexSae", T_Tests_AnchorsEvexSae), ("Tests.AnchorsAes", T_Tests_AnchorsAes), ("Tests.AnchorsEvexMovB", T_Tests_AnchorsEvexMovB), ("Tests.AlignProbeTheorems", T_Tests_AlignProbeTheorems), ("Tests.AnchorsMovmsk", T_Tests_AnchorsMovmsk), ("Tests.AnchorsShufM", T_Tests_AnchorsShufM), ("Tests.AnchorsMmxSilF", T_Tests_AnchorsMmxSilF)] Mv.siteRows args
