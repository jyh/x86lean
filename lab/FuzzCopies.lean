import Model
import Moved.Gen
import Fuzz
set_option compiler.extract_closed false
set_option maxRecDepth 100000
gen_copies Fuzz.run Fuzz.und as F
