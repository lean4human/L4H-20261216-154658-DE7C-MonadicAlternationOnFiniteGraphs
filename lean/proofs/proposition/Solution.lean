import Target
import Bounds
import Formulas
import Construction

open MonAlt

theorem wishpool_solution : wishpool_target_prop := by
  have hb := base_codes
  have hu := upper displays
  intro k
  obtain ⟨p,hp⟩ := hu k
  refine ⟨p, fun q => ?_⟩
  obtain ⟨m,D,hm,hD,hq⟩ := lower hb q
  obtain ⟨v,hv,B,hmid,hB⟩ := hp m D hm hD
  by_contra h
  apply hq v B hmid
  intro x y
  have he : truth37448 (B.g x y) p Fin.elim0 ↔ truth37448 (B.g x y) q Fin.elim0 :=
    Classical.byContradiction fun hn => h ⟨v,hv,B.g x y,B.irrefl x y,B.symm x y,hn⟩
  exact he.symm.trans (hB x y)
