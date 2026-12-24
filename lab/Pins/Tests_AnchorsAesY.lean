import Model
import Moved.Gen
import Tests.AnchorsAesY
set_option compiler.extract_closed false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
gen_pins Tests.AnchorsAesY as T_Tests_AnchorsAesY
