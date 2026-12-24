import Model
import Moved.Gen
import Tests.AnchorsAes
set_option compiler.extract_closed false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
gen_pins Tests.AnchorsAes as T_Tests_AnchorsAes
