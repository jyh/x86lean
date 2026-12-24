import Model
import Moved.Gen
import Tests.AnchorsMmxSilB
set_option compiler.extract_closed false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
gen_pins Tests.AnchorsMmxSilB as T_Tests_AnchorsMmxSilB
