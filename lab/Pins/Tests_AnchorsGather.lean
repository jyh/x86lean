import Model
import Moved.Gen
import Tests.AnchorsGather
set_option compiler.extract_closed false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
gen_pins Tests.AnchorsGather as T_Tests_AnchorsGather
