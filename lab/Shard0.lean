import Pins.Tests_Vectors
import Pins.Tests_AnchorsVexSilG
import Pins.Tests_AnchorsVexSilJ
import Pins.Tests_AnchorsVexSilE
import Pins.Tests_AnchorsEvexQmul
import Pins.Tests_AnchorsVexSilI
import Pins.Tests_AnchorsVexSilW
import Pins.Tests_AnchorsShufM
import Pins.Tests_CoverageMmx
import Moved.Drive
unsafe def main (args : List String) : IO UInt32 := Moved.drivePins [("Tests.Vectors", T_Tests_Vectors), ("Tests.AnchorsVexSilG", T_Tests_AnchorsVexSilG), ("Tests.AnchorsVexSilJ", T_Tests_AnchorsVexSilJ), ("Tests.AnchorsVexSilE", T_Tests_AnchorsVexSilE), ("Tests.AnchorsEvexQmul", T_Tests_AnchorsEvexQmul), ("Tests.AnchorsVexSilI", T_Tests_AnchorsVexSilI), ("Tests.AnchorsVexSilW", T_Tests_AnchorsVexSilW), ("Tests.AnchorsShufM", T_Tests_AnchorsShufM), ("Tests.CoverageMmx", T_Tests_CoverageMmx)] Mv.siteRows args
