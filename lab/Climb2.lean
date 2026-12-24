import EveryLemmas
/-! Row 504 (d), the open rows again: each lemma of `every` at reducible transparency first, so that one that does not fit is refused at once and spends no heartbeats. SHARD is written by the job. -/
open X86 Moved.Static
set_option maxRecDepth 100000
set_option maxHeartbeats 400000
macro "every2" : tactic => `(tactic| first
  | with_reducible rfl
  | with_reducible exact in_low _ (by decide) | with_reducible exact out_low _ (by decide) | with_reducible exact out_shl _ (by decide)
  | with_reducible exact or_gone _ _ (by decide)
  | (cases_fin <;> with_reducible rfl)
  | omega)
same_climb "lab/same-open-SHARD.txt" 4 by every2
same_axioms
