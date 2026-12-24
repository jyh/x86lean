import PinsUnd.Nonvacuity
import PinsUnd.Vectors
import PinsUnd.Coverage
import PinsUnd.Anchors
import PinsUnd.Numbers
import Moved.Drive
unsafe def main (args : List String) : IO UInt32 := Moved.drivePins [("Tests.Nonvacuity", U_Nonvacuity), ("Tests.Vectors", U_Vectors), ("Tests.Coverage", U_Coverage), ("Tests.Anchors", U_Anchors), ("Tests.Numbers", U_Numbers)] Mv.siteRows args
