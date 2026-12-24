import Moved.NumCore
import X86
open Lean Meta Moved
run_meta do
  let env ← getEnv
  let (vs, st, bad) ← Num.values (fun m => m.getRoot == `X86) `X86.step
  IO.println s!"definitions with a number {vs.size} · numbers {st.sites.size} · held {st.held.size} · not type correct {bad}"
  for s in st.sites do IO.println s!"SITE\t{s.id}\t{moduleOf env s.decl}\t{s.decl}\t{s.kind}\t{s.text}"
  for (d, w) in st.held do IO.println s!"HELD\t{moduleOf env d}\t{d}\t{w}"
