import Model
import Moved.Gen
import Tests.AnchorsVexSilB
set_option compiler.extract_closed false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
gen_pins Tests.AnchorsVexSilB as T_Tests_AnchorsVexSilB
