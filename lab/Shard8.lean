import Pins.Tests_AnchorsFma
import Pins.Tests_AnchorsEvexShuf
import Pins.Tests_AnchorsEvexB
import Pins.Tests_AnchorsVexSilO
import Pins.Tests_AnchorsEvexMd
import Pins.Tests_AnchorsKstore
import Pins.Tests_AnchorsVexSilBM
import Pins.Tests_AnchorsVexSilI
import Pins.Tests_AnchorsSimdB
import Pins.Tests_Logic
import Pins.Tests_AnchorsMmxMov
import Moved.Drive
unsafe def main (args : List String) : IO UInt32 := Moved.drivePins [("Tests.AnchorsFma", T_Tests_AnchorsFma), ("Tests.AnchorsEvexShuf", T_Tests_AnchorsEvexShuf), ("Tests.AnchorsEvexB", T_Tests_AnchorsEvexB), ("Tests.AnchorsVexSilO", T_Tests_AnchorsVexSilO), ("Tests.AnchorsEvexMd", T_Tests_AnchorsEvexMd), ("Tests.AnchorsKstore", T_Tests_AnchorsKstore), ("Tests.AnchorsVexSilBM", T_Tests_AnchorsVexSilBM), ("Tests.AnchorsVexSilI", T_Tests_AnchorsVexSilI), ("Tests.AnchorsSimdB", T_Tests_AnchorsSimdB), ("Tests.Logic", T_Tests_Logic), ("Tests.AnchorsMmxMov", T_Tests_AnchorsMmxMov)] Mv.siteRows args
