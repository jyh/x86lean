import Model
import Moved.Gen
import Tests.AnchorsVexSilZ
set_option compiler.extract_closed false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
gen_pins Tests.AnchorsVexSilZ as T_Tests_AnchorsVexSilZ
