import Model
import Moved.Gen
import Tests.AnchorsVexSilW
set_option compiler.extract_closed false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
gen_pins Tests.AnchorsVexSilW as T_Tests_AnchorsVexSilW
