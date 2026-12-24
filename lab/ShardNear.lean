import Pins.Tests_Numbers
import Pins.Tests_NumbersInst
import Moved.Drive
unsafe def main (args : List String) : IO UInt32 := Moved.drivePins [("Tests.Numbers", T_Tests_Numbers), ("Tests.NumbersInst", T_Tests_NumbersInst)] Mv.siteRows args
