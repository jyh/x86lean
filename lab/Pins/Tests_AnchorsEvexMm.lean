import Model
import Moved.Gen
import Tests.AnchorsEvexMm
set_option compiler.extract_closed false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
gen_pins Tests.AnchorsEvexMm as T_Tests_AnchorsEvexMm
