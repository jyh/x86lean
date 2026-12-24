import Model
import Moved.Gen
import Tests.AnchorsEvexKc
set_option compiler.extract_closed false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
gen_pins Tests.AnchorsEvexKc as T_Tests_AnchorsEvexKc
