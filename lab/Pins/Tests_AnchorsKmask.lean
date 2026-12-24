import Model
import Moved.Gen
import Tests.AnchorsKmask
set_option compiler.extract_closed false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
gen_pins Tests.AnchorsKmask as T_Tests_AnchorsKmask
