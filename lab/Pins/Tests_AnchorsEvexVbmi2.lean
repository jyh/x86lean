import Model
import Moved.Gen
import Tests.AnchorsEvexVbmi2
set_option compiler.extract_closed false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
gen_pins Tests.AnchorsEvexVbmi2 as T_Tests_AnchorsEvexVbmi2
