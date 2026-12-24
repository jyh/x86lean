import X86
import Tests.Vectors
/-! One case of the differential: the state after the step, as Main.lean renders it, and what is undefined there. -/
open X86 X86.Tests
namespace Cases
def post (v : Vec) (pre : Cpu) : String := (step v.instr pre).render windows
def und (v : Vec) (pre : Cpu) : List String := undefinedFlags v.instr pre ++ undefinedRegs v.instr pre
end Cases
