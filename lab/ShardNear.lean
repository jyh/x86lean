import Pins.Tests_AnchorsKsel
import Pins.Tests_Numbers
import Pins.Tests_AnchorsPcmp
import Pins.Tests_AnchorsTail
import Pins.Tests_AnchorsEvexSae
import Pins.Tests_AnchorsEvexMm
import Pins.Tests_AnchorsEvexRs
import Moved.Drive
unsafe def main (args : List String) : IO UInt32 := Moved.drivePins [("Tests.AnchorsKsel", T_Tests_AnchorsKsel), ("Tests.Numbers", T_Tests_Numbers), ("Tests.AnchorsPcmp", T_Tests_AnchorsPcmp), ("Tests.AnchorsTail", T_Tests_AnchorsTail), ("Tests.AnchorsEvexSae", T_Tests_AnchorsEvexSae), ("Tests.AnchorsEvexMm", T_Tests_AnchorsEvexMm), ("Tests.AnchorsEvexRs", T_Tests_AnchorsEvexRs)] Mv.siteRows args
