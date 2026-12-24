import Moved.UndCore
import X86
open Lean Meta Moved
run_meta do
  let env ← getEnv
  let (vs, st, bad, read) ← Und.values (fun m => m.getRoot == `X86)
  IO.println s!"definitions read {read.size} · with a site {vs.size} · sites {st.sites.size} · held {st.held.size} · not type correct {bad}"
  for d in read do IO.println s!"READ\t{moduleOf env d}\t{d}"
  for s in st.sites do IO.println s!"SITE\t{s.id}\t{moduleOf env s.decl}\t{s.decl}\t{s.kind}\t{s.text}"
  for (d, w) in st.held do IO.println s!"HELD\t{moduleOf env d}\t{d}\t{w}"
