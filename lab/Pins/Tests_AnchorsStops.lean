import Model
import Moved.Gen
import Tests.AnchorsStops
set_option compiler.extract_closed false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
gen_pins Tests.AnchorsStops as T_Tests_AnchorsStops
