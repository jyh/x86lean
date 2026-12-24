import Model
import Moved.Gen
import Tests.CoverageVex256
set_option compiler.extract_closed false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
gen_pins Tests.CoverageVex256 as T_Tests_CoverageVex256
