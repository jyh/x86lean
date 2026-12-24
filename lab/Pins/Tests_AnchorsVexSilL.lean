import Model
import Moved.Gen
import Tests.AnchorsVexSilL
set_option compiler.extract_closed false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
gen_pins Tests.AnchorsVexSilL as T_Tests_AnchorsVexSilL
