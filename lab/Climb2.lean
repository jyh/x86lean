import EveryMore
/-! Row 504 (d), the open rows again: each lemma of `every` at reducible transparency first, so that one that does not fit is refused at once and spends no heartbeats. SHARD is written by the job. -/
open X86 Moved.Static
set_option maxRecDepth 100000
set_option maxHeartbeats 400000
macro "every2" : tactic => `(tactic| first
  | with_reducible rfl
  | with_reducible exact in_low _ (by decide) | with_reducible exact out_low _ (by decide) | with_reducible exact out_shl _ (by decide)
  | with_reducible exact or_gone _ _ (by decide)
  | with_reducible exact count_in _ _ | with_reducible exact count_out _ _ | with_reducible exact mshift_in _ _ | with_reducible exact mshift_out _ _
  | with_reducible exact in_mod _ (by decide) | with_reducible exact out_mod _ (by decide)
  | with_reducible exact in_ext _ (by decide) | with_reducible exact out_ext _ (by decide)
  | with_reducible exact evex128 _ _ _ | with_reducible exact evex256 _ _ _ | with_reducible exact write256 _ _ _
  | with_reducible exact write_out_w _ _ _ | with_reducible exact write_out_d _ _ _
  | with_reducible exact sub_one_in _ _ _ | with_reducible exact sub_one_out _ _ _ | with_reducible exact add_one_in _ _ _ | with_reducible exact add_one_out _ _ _
  | (cases_fin <;> with_reducible rfl)
  | omega)
same_climb "lab/same-open-SHARD.txt" 4 by every2
same_axioms
