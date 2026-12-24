import Moved.Prove
/-! The arms of `same_conditions`. Lines 6 and 7 must be errors, each for its own reason: a condition without its calls (`X86.dnLane` alone is named); an exception without a condition
(`X86.step` alone is named). Line 8 must pass and say "1 asked of no call by name". Until 12-24 the list after `but` was read as empty, and line 7 was red for line 6's reason. -/
open X86 Moved.Static
same_if X86.dnLane := fun _ _ t _ => 1 ≤ t
same_conditions
same_conditions but X86.dnLane X86.step
same_conditions but X86.dnLane
