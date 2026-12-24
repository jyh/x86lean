import Model
import Moved.Gen
import Tests.AnchorsMovmsk
set_option compiler.extract_closed false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
gen_pins Tests.AnchorsMovmsk as T_Tests_AnchorsMovmsk
