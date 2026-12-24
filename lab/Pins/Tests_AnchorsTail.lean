import Model
import Moved.Gen
import Tests.AnchorsTail
set_option compiler.extract_closed false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
gen_pins Tests.AnchorsTail as T_Tests_AnchorsTail
