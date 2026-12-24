import Pins.Tests_AnchorsAes
import Pins.Tests_AnchorsSha
import Moved.Drive
unsafe def main (args : List String) : IO UInt32 := Moved.drivePins [("Tests.AnchorsAes", T_Tests_AnchorsAes), ("Tests.AnchorsSha", T_Tests_AnchorsSha)] Mv.siteRows args
