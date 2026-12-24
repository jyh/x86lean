import Model
import Moved.Gen
import Tests.AnchorsEvexScatter
set_option compiler.extract_closed false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
gen_pins Tests.AnchorsEvexScatter as T_Tests_AnchorsEvexScatter
