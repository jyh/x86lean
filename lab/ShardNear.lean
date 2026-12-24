import Pins.Tests_AnchorsEvexShift
import Pins.Tests_AnchorsEvexCd
import Pins.Tests_Numbers
import Moved.Drive
unsafe def main (args : List String) : IO UInt32 := Moved.drivePins [("Tests.AnchorsEvexShift", T_Tests_AnchorsEvexShift), ("Tests.AnchorsEvexCd", T_Tests_AnchorsEvexCd), ("Tests.Numbers", T_Tests_Numbers)] Mv.siteRows args
