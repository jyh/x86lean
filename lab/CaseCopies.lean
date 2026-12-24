import Model
import Moved.Gen
import Cases
set_option compiler.extract_closed false
set_option maxRecDepth 100000
gen_copies Cases.post Cases.und as C
