import Pins.Tests_AnchorsEvexBlk
import Pins.Tests_AnchorsEvexKf
import Pins.Tests_AnchorsVexSil
import Pins.Tests_AnchorsMxcsr
import Pins.Tests_AnchorsEvexKd
import Pins.Tests_AnchorsKmask
import Pins.Tests_AnchorsEvexVnni
import Pins.Tests_AnchorsVexSilC
import Pins.Tests_AnchorsVexSilR
import Pins.Tests_FlagsKept
import Pins.Tests_LogicRead
import Moved.Drive
unsafe def main (args : List String) : IO UInt32 := Moved.drivePins [("Tests.AnchorsEvexBlk", T_Tests_AnchorsEvexBlk), ("Tests.AnchorsEvexKf", T_Tests_AnchorsEvexKf), ("Tests.AnchorsVexSil", T_Tests_AnchorsVexSil), ("Tests.AnchorsMxcsr", T_Tests_AnchorsMxcsr), ("Tests.AnchorsEvexKd", T_Tests_AnchorsEvexKd), ("Tests.AnchorsKmask", T_Tests_AnchorsKmask), ("Tests.AnchorsEvexVnni", T_Tests_AnchorsEvexVnni), ("Tests.AnchorsVexSilC", T_Tests_AnchorsVexSilC), ("Tests.AnchorsVexSilR", T_Tests_AnchorsVexSilR), ("Tests.FlagsKept", T_Tests_FlagsKept), ("Tests.LogicRead", T_Tests_LogicRead)] Mv.siteRows args
