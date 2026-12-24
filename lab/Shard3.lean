import Pins.Tests_AnchorsEvexBlk
import Pins.Tests_AnchorsEvexKf
import Pins.Tests_AnchorsVexSil
import Pins.Tests_AnchorsVexSilN
import Pins.Tests_Program
import Pins.Tests_AnchorsKmask
import Pins.Tests_AnchorsVexFp
import Pins.Tests_AnchorsVexSilC
import Pins.Tests_AnchorsSha
import Pins.Tests_AnchorsAesY
import Pins.Tests_LogicMemRel
import Moved.Drive
unsafe def main (args : List String) : IO UInt32 := Moved.drivePins [("Tests.AnchorsEvexBlk", T_Tests_AnchorsEvexBlk), ("Tests.AnchorsEvexKf", T_Tests_AnchorsEvexKf), ("Tests.AnchorsVexSil", T_Tests_AnchorsVexSil), ("Tests.AnchorsVexSilN", T_Tests_AnchorsVexSilN), ("Tests.Program", T_Tests_Program), ("Tests.AnchorsKmask", T_Tests_AnchorsKmask), ("Tests.AnchorsVexFp", T_Tests_AnchorsVexFp), ("Tests.AnchorsVexSilC", T_Tests_AnchorsVexSilC), ("Tests.AnchorsSha", T_Tests_AnchorsSha), ("Tests.AnchorsAesY", T_Tests_AnchorsAesY), ("Tests.LogicMemRel", T_Tests_LogicMemRel)] Mv.siteRows args
