import Moved.Prove
/-! The red arms of `same_conditions`: a condition without its calls; an exception without a condition. Each must be an error. -/
open X86 Moved.Static
same_if X86.dnLane := fun _ _ t _ => 1 ≤ t
same_conditions
same_conditions but X86.step
