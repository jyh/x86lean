import Model
import Moved.Gen
import Tests.AnchorsEvexBcast
set_option compiler.extract_closed false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
gen_pins Tests.AnchorsEvexBcast as T_Tests_AnchorsEvexBcast
