import Formulas
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option

namespace MonAlt
namespace Physical

variable {m k D : ℕ}

-- A missing label represents the single root above the top set layer.
abbrev Label (m k : ℕ) := Option (Σ h : Fin (k+1), Tower m h.val)
abbrev Place (m k : ℕ) := Bool × Label m k

def lab (h : ℕ) (a : h ≤ k) (x : Tower m h) : Label m k :=
  some ⟨⟨h, Nat.lt_succ_of_le a⟩, x⟩

def rank : Label m k → ℕ
  | none => k+1
  | some x => x.1.val

theorem lab_inj {h : ℕ} {a : h ≤ k} {x y : Tower m h} (e : lab h a x = lab h a y) :
    x = y := by
  exact eq_of_heq (Sigma.mk.inj (Option.some.inj e)).2

def count (p : Place m k) := tag k p.1 (rank p.2)

def port (b : Bool) (i : Tower m 0) : Place m k := (b, lab 0 (Nat.zero_le k) i)

def wall (D : ℕ) (b : Bool) := if b then D else 0

inductive V (m k D : ℕ)
  | site (p : Place m k)
  | twig (p : Place m k) (t : Fin (count p))
  | run (n : Fin (D+1)) (i : Tower m 0)

open V

instance : Finite (V m k D) := by
  let _ : ∀ h : ℕ, Fintype (Tower m h) := fun h => Fintype.ofFinite _
  let f : Place m k ⊕ (Σ p : Place m k, Fin (count p)) ⊕ (Fin (D+1) × Tower m 0) → V m k D :=
    Sum.elim site (Sum.elim (fun a => twig a.1 a.2) (fun b => run b.1 b.2))
  refine Finite.of_surjective f ?_
  intro v
  cases v with
  | site p => exact ⟨.inl p,rfl⟩
  | twig p t => exact ⟨.inr (.inl ⟨p,t⟩),rfl⟩
  | run n i => exact ⟨.inr (.inr (n,i)),rfl⟩

def level : V m k D → ℕ
  | site p | twig p _ => wall D p.1
  | run n _ => n.val

def down (X : Tower m (k+1)) (p q : Label m k) : Prop :=
  (∃ (h : ℕ) (a : h+1 ≤ k) (u : Tower m (h+1)) (i : Tower m h),
    p = lab (h+1) a u ∧ q = lab h (Nat.le_of_succ_le a) i ∧
    i ∈ (show Set (Tower m h) from u)) ∨
  (p = none ∧ ∃ i : Tower m k, q = lab k le_rfl i ∧ i ∈ (show Set (Tower m k) from X))

theorem down_rank {X : Tower m (k+1)} {p q : Label m k} (h : down X p q) :
    rank p = rank q + 1 := by
  rcases h with ⟨_, _, _, _, rfl, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ <;> rfl

theorem down_lab (X : Tower m (k+1)) (h : ℕ) (a : h+1 ≤ k)
    (u : Tower m (h+1)) (i : Tower m h) :
    down X (lab (h+1) a u) (lab h (Nat.le_of_succ_le a) i) ↔
      i ∈ (show Set (Tower m h) from u) := by
  constructor
  · rintro (⟨t, ht, v, j, hp, hq, e⟩ | ⟨hp, _⟩)
    · have et : h = t := congrArg rank hq
      subst t
      obtain rfl := lab_inj hp
      obtain rfl := lab_inj hq
      exact e
    · cases hp
  · exact fun e => .inl ⟨h,a,u,i,rfl,rfl,e⟩

theorem down_root (X : Tower m (k+1)) (i : Tower m k) :
    down X none (lab k le_rfl i) ↔ i ∈ (show Set (Tower m k) from X) := by
  constructor
  · rintro (⟨_, _, _, _, hp, _⟩ | ⟨_, j, hq, e⟩)
    · cases hp
    · obtain rfl := lab_inj hq
      exact e
  · exact fun e => .inr ⟨rfl,i,rfl,e⟩

def among (X : Tower m (k+1)) (p q : Label m k) := down X p q ∨ down X q p

def touch (p : Place m k) (n : Fin (D+1)) (i : Tower m 0) : Prop :=
  p = port p.1 i ∧ n.val = wall D p.1

def adj (X Y : Tower m (k+1)) : V m k D → V m k D → Prop
  | site p, site q => p.1 = q.1 ∧ among (if p.1 then Y else X) p.2 q.2
  | site p, twig q _ => p = q
  | twig p _, site q => p = q
  | site p, run n i | run n i, site p => touch p n i
  | run n i, run l j => i = j ∧ (n.val + 1 = l.val ∨ l.val + 1 = n.val)
  | _, _ => False

variable (X Y : Tower m (k+1))

theorem adj_symm (x y : V m k D) (e : adj X Y x y) : adj X Y y x := by
  cases x <;> cases y <;> simp only [adj] at *
  · exact ⟨e.1.symm, by rw [← e.1]; exact e.2.symm⟩
  · exact e.symm
  · exact e
  · exact e.symm
  · exact e
  · exact ⟨e.1.symm, e.2.symm⟩

theorem adj_irrefl (x : V m k D) : ¬ adj X Y x x := by
  cases x with
  | site p =>
    rintro ⟨_, h | h⟩ <;> have := down_rank h <;> omega
  | twig => exact id
  | run => simp [adj]

theorem level_bound (x : V m k D) : level x ≤ D := by
  cases x <;> simp only [level, wall]
  all_goals first | omega | split <;> omega

theorem level_step (x y : V m k D) (e : adj X Y x y) : level x ≤ level y + 1 := by
  cases x <;> cases y <;> simp only [adj, level, touch] at *
  · rw [e.1]; omega
  · rw [e]; omega
  · omega
  · rw [e]; omega
  · omega
  · omega

theorem left (x y : V m k D) (hx : level x < D) : adj X Y x y ↔ adj X X x y := by
  cases x <;> cases y <;> try rfl
  rename_i p q
  have hp : p.1 = false := by
    cases hb : p.1
    · rfl
    · simp [level, wall, hb] at hx
  simp [adj, hp]

theorem right (x y : V m k D) (hx : 0 < level x) : adj X Y x y ↔ adj Y Y x y := by
  cases x <;> cases y <;> try rfl
  rename_i p q
  have hp : p.1 = true := by
    cases hb : p.1
    · simp [level, wall, hb] at hx
    · rfl
  simp [adj, hp]

theorem not_leaf {A : Type} {G : A → A → Prop} {x y z : A}
    (h : G x y) (e : G x z) (ne : y ≠ z) : ¬ Leaf G x := by
  rintro ⟨w, hw⟩
  exact ne (((hw y).mp h).trans ((hw z).mp e).symm)

theorem not_site (p : Place m k) : ¬ Leaf (adj X Y (D:=D)) (site p) := by
  have hc : 2 ≤ count p := by unfold count tag; split <;> omega
  refine not_leaf (y:=twig p ⟨0, by omega⟩) (z:=twig p ⟨1, by omega⟩) rfl rfl ?_
  intro h
  have he := eq_of_heq (twig.inj h).2
  exact Nat.zero_ne_one (congrArg Fin.val he)

theorem leaf_twig (p : Place m k) (t : Fin (count p)) :
    Leaf (adj X Y (D:=D)) (twig p t) := by
  refine ⟨site p, ?_⟩
  intro z
  cases z <;> simp [adj, eq_comm]

theorem not_run (hd : 2 ≤ D) (n : Fin (D+1)) (i : Tower m 0) :
    ¬ Leaf (adj X Y (D:=D)) (run n i) := by
  by_cases h0 : n.val = 0
  · refine not_leaf (y:=site (port false i)) (z:=run ⟨1, by omega⟩ i)
      ⟨rfl,h0⟩ ⟨rfl, .inl (by simp [h0])⟩ (by simp)
  by_cases hD : n.val = D
  · refine not_leaf (y:=site (port true i)) (z:=run ⟨D-1, by omega⟩ i)
      ⟨rfl,hD⟩ ⟨rfl, .inr (by simp only; omega)⟩ (by simp)
  refine not_leaf (y:=run ⟨n.val-1, by omega⟩ i) (z:=run ⟨n.val+1, by omega⟩ i)
    ⟨rfl, .inr (by simp only; omega)⟩ ⟨rfl, .inl rfl⟩ ?_
  simp

theorem tag_le {A : Type} {G : A → A → Prop} {x : A} {s t : ℕ}
    (hs : Tag G s x) (ht : Tag G t x) : s ≤ t := by
  obtain ⟨f, hf, ef⟩ := hs
  obtain ⟨g, _, eg⟩ := ht
  have h : ∀ i, ∃ j, g j = f i := fun i => (eg _).mp ((ef _).mpr ⟨i,rfl⟩)
  let a := fun i => (h i).choose
  have ha (i) : g (a i) = f i := (h i).choose_spec
  have inj : Function.Injective a := by
    intro i j e
    apply hf
    rw [← ha i, ← ha j, e]
  simpa using Fintype.card_le_of_injective a inj

theorem tag_eq {A : Type} {G : A → A → Prop} {x : A} {s t : ℕ}
    (hs : Tag G s x) (ht : Tag G t x) : s = t :=
  Nat.le_antisymm (tag_le hs ht) (tag_le ht hs)

theorem tag_none {A : Type} {G : A → A → Prop} {x : A}
    (h : ∀ z, G x z → ¬ Leaf G z) : Tag G 0 x := by
  refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
  intro z
  exact ⟨fun e => (h z e.1 e.2).elim, fun ⟨i,_⟩ => Fin.elim0 i⟩

theorem tag_site (hd : 2 ≤ D) (p : Place m k) :
    Tag (adj X Y (D:=D)) (count p) (site p) := by
  refine ⟨twig p, ?_, ?_⟩
  · intro i j e
    exact eq_of_heq (twig.inj e).2
  · intro z
    constructor
    · rintro ⟨hz,hl⟩
      cases z with
      | site q => exact (not_site X Y q hl).elim
      | run n i => exact (not_run X Y hd n i hl).elim
      | twig q t =>
        change p = q at hz
        subst q
        exact ⟨t, rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨rfl,leaf_twig X Y p i⟩

theorem tag_run (hd : 2 ≤ D) (n : Fin (D+1)) (i : Tower m 0) :
    Tag (adj X Y (D:=D)) 0 (run n i) := by
  apply tag_none
  rintro (p | ⟨p,t⟩ | ⟨s,j⟩) e
  · exact not_site X Y p
  · exact False.elim e
  · exact not_run X Y hd s j

theorem tag_twig (p : Place m k) (t : Fin (count p)) :
    Tag (adj X Y (D:=D)) 0 (twig p t) := by
  apply tag_none
  intro z e
  cases z with
  | site q => exact not_site X Y q
  | twig | run => exact False.elim e

theorem tag_inj {b c : Bool} {h t : ℕ} (e : tag k b h = tag k c t) :
    b = c ∧ h = t := by
  cases b <;> cases c <;> simp [tag] at * <;> omega

theorem tag_exact (hd : 2 ≤ D) (z : V m k D) (b : Bool) (h : ℕ) :
    Tag (adj X Y) (tag k b h) z ↔ ∃ l : Label m k, rank l = h ∧ z = site (b,l) := by
  constructor
  · intro e
    have pos : 0 < tag k b h := by unfold tag; split <;> omega
    cases z with
    | site p =>
      obtain ⟨c,l⟩ := p
      obtain ⟨rfl,he⟩ := tag_inj (tag_eq (tag_site X Y hd (c,l)) e)
      exact ⟨l,he,rfl⟩
    | run n i => exact (Nat.ne_of_gt pos (tag_eq e (tag_run X Y hd n i))).elim
    | twig p t => exact (Nat.ne_of_gt pos (tag_eq e (tag_twig X Y p t))).elim
  · rintro ⟨l,rfl,rfl⟩
    exact tag_site X Y hd (b,l)

theorem wire_zero (hd : 2 ≤ D) (p : Place m k)
    (h : Wire (adj X Y (D:=D)) k (site p)) : rank p.2 = 0 := by
  have t := tag_site X Y hd p
  rcases h with e | e | e
  · have hc : 2 ≤ count p := by unfold count tag; split <;> omega
    have := tag_eq t e
    omega
  · exact (tag_inj (tag_eq t e)).2
  · exact (tag_inj (tag_eq t e)).2

theorem port_wire (hd : 2 ≤ D) (b : Bool) (i : Tower m 0) :
    Wire (adj X Y (D:=D)) k (site (port b i)) := by
  have h := tag_site X Y hd (port b i)
  cases b
  · exact .inr (.inl h)
  · exact .inr (.inr h)

theorem cross (hd : 2 ≤ D) (C : Set (V m k D)) (hc : Routed (adj X Y) k C)
    (i : Tower m 0) : site (port false i) ∈ C ↔ site (port true i) ∈ C := by
  have w (n : Fin (D+1)) : Wire (adj X Y (D:=D)) k (run n i) :=
    .inl (tag_run X Y hd n i)
  have h (n : ℕ) (hn : n ≤ D) :
      site (port false i) ∈ C ↔ run ⟨n,Nat.lt_succ_of_le hn⟩ i ∈ C := by
    induction n with
    | zero => exact hc _ _ (port_wire X Y hd false i) (w _) ⟨rfl,rfl⟩
    | succ n ih =>
      exact (ih (by omega)).trans (hc _ _ (w _) (w _) ⟨rfl, .inl rfl⟩)
  exact (h D le_rfl).trans (hc _ _ (w _) (port_wire X Y hd true i) ⟨rfl,rfl⟩)

def selected (S : Set (Tower m 0)) (p : Place m k) : Prop :=
  ∃ i, p = port p.1 i ∧ i ∈ S

theorem at_port (S : Set (Tower m 0)) (b : Bool) (i : Tower m 0) :
    selected (k:=k) S (port b i) ↔ i ∈ S := by
  constructor
  · rintro ⟨j,e,h⟩
    have hi : i = j := lab_inj (a:=Nat.zero_le k) (congrArg Prod.snd e)
    exact hi.symm ▸ h
  · exact fun h => ⟨i,rfl,h⟩

def paint (S : Set (Tower m 0)) : Set (V m k D)
  | site p | twig p _ => selected S p
  | run _ i => i ∈ S

theorem routed (hd : 2 ≤ D) (S : Set (Tower m 0)) :
    Routed (adj X Y (D:=D)) k (paint S) := by
  intro x y hx hy e
  cases x <;> cases y <;> simp only [adj] at e
  · rename_i p q
    have hp := wire_zero X Y hd p hx
    have hq := wire_zero X Y hd q hy
    rcases e.2 with h | h <;> have := down_rank h <;> omega
  · rename_i p q t
    change selected S p ↔ selected S q
    rw [e]
  · rename_i p n i
    change selected S p ↔ i ∈ S
    rw [e.1]
    exact at_port S _ i
  · rename_i p t q
    change selected S p ↔ selected S q
    rw [e]
  · rename_i n i p
    change i ∈ S ↔ selected S p
    rw [e.1]
    exact (at_port S _ i).symm
  · rename_i n i r j
    change i ∈ S ↔ j ∈ S
    rw [e.1]

def raw (hd : 2 ≤ D) : Display (adj X Y (D:=D)) m k X Y where
  atom b h a i := site (b, lab h a i)
  root b := site (b,none)
  atom_tag b h a z := by
    rw [tag_exact X Y hd]
    constructor
    · rintro ⟨l,hr,rfl⟩
      cases l with
      | none => change k+1 = h at hr; omega
      | some s =>
        obtain ⟨⟨t,ht⟩,i⟩ := s
        change t = h at hr
        subst h
        exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨lab h a i,rfl,rfl⟩
  root_tag b z := by
    rw [tag_exact X Y hd]
    constructor
    · rintro ⟨l,hr,rfl⟩
      cases l with
      | none => rfl
      | some s => change s.1.val = k+1 at hr; omega
    · rintro rfl
      exact ⟨none,rfl,rfl⟩
  incidence b h a i u := by
    simp only [adj, true_and, among, down_lab]
    apply or_iff_left_of_imp
    intro e
    have := down_rank e
    simp [lab,rank] at this
    omega
  top b i := by
    simp only [adj, true_and, among, down_root]
    apply or_iff_left_of_imp
    intro e
    have := down_rank e
    simp [lab,rank] at this
    omega
  cross := cross X Y hd
  route S := ⟨paint S, routed X Y hd S, fun b i => at_port S b i⟩

section Transport

variable {A B : Type} {G : A → A → Prop} {H : B → B → Prop}
  (e : A ≃ B) (h : ∀ x y, H (e x) (e y) ↔ G x y)

include h

theorem leaf_iso (x : A) : Leaf H (e x) ↔ Leaf G x := by
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨e.symm w, fun z => ?_⟩
    rw [← h, hw, Equiv.eq_symm_apply]
  · rintro ⟨w,hw⟩
    refine ⟨e w, ?_⟩
    intro z
    obtain ⟨z,rfl⟩ := e.surjective z
    rw [h,hw,e.injective.eq_iff]

theorem tag_iso (t : ℕ) (x : A) : Tag H t (e x) ↔ Tag G t x := by
  constructor
  · rintro ⟨f,hf,hq⟩
    refine ⟨e.symm ∘ f,e.symm.injective.comp hf,fun z => ?_⟩
    rw [← h, ← leaf_iso e h, hq]
    simp only [Function.comp_apply, Equiv.symm_apply_eq]
  · rintro ⟨f,hf,hq⟩
    refine ⟨e ∘ f,e.injective.comp hf,?_⟩
    intro z
    obtain ⟨z,rfl⟩ := e.surjective z
    rw [h,leaf_iso e h,hq]
    simp only [Function.comp_apply, e.injective.eq_iff]

theorem wire_iso (x : A) : Wire H k (e x) ↔ Wire G k x := by
  simp only [Wire, tag_iso e h]

def transport (d : Display G m k X Y) (e : A ≃ B)
    (r : ∀ x y, H (e x) (e y) ↔ G x y) : Display H m k X Y where
  atom b t a i := e (d.atom b t a i)
  root b := e (d.root b)
  atom_tag b t a z := by
    obtain ⟨z,rfl⟩ := e.surjective z
    simp only [tag_iso e r, d.atom_tag b t a, e.injective.eq_iff]
  root_tag b z := by
    obtain ⟨z,rfl⟩ := e.surjective z
    rw [tag_iso e r,d.root_tag,e.injective.eq_iff]
  incidence b t a i u := (r _ _).trans (d.incidence b t a i u)
  top b i := (r _ _).trans (d.top b i)
  cross C hc i := by
    refine d.cross (e ⁻¹' C) ?_ i
    intro x y hx hy xy
    exact hc _ _ ((wire_iso e r _).mpr hx) ((wire_iso e r _).mpr hy) ((r _ _).mpr xy)
  route S := by
    obtain ⟨C,hc,hp⟩ := d.route S
    refine ⟨e.symm ⁻¹' C,?_,?_⟩
    · intro x y
      obtain ⟨x,rfl⟩ := e.surjective x
      obtain ⟨y,rfl⟩ := e.surjective y
      simp only [wire_iso e r, r, Set.mem_preimage, Equiv.symm_apply_apply]
      exact hc x y
    · intro b i
      simp only [Set.mem_preimage,Equiv.symm_apply_apply,hp]

end Transport

variable {v : ℕ}

def bridge (e : V m k D ≃ Fin v) : Bridge (Tower m (k+1)) D v where
  g x y i j := adj x y (e.symm i) (e.symm j)
  layer i := level (e.symm i)
  bound _ := level_bound _
  step x y _ _ := level_step x y _ _
  left x y _ _ hi _ := left x y _ _ hi
  right x y _ _ hi _ := right x y _ _ hi
  symm x y _ _ := adj_symm x y _ _
  irrefl x y _ := adj_irrefl x y _

theorem middle_bound (e : V m k D ≃ Fin v) :
    Nat.card (Middle (bridge e)) ≤ (D+1) * m := by
  let path := fun p : Fin (D+1) × Tower m 0 => e (run p.1 p.2)
  have hp (z : Middle (bridge e)) : ∃ p, path p = z.val := by
    have h : 0 < level (e.symm z.val) ∧ level (e.symm z.val) < D := z.property
    cases hz : e.symm z.val with
    | site p =>
      rw [hz] at h
      cases hb : p.1 <;> simp [level, wall, hb] at h
    | twig p t =>
      rw [hz] at h
      cases hb : p.1 <;> simp [level, wall, hb] at h
    | run n i =>
      exact ⟨(n,i), (congrArg e hz.symm).trans (e.apply_symm_apply _)⟩
  let f := fun z => (hp z).choose
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact (hp x).choose_spec.symm.trans ((congrArg path h).trans (hp y).choose_spec)
  have hc := Nat.card_le_card_of_injective f hf
  change Nat.card (Middle (bridge e)) ≤ Nat.card (Fin (D+1) × Fin m) at hc
  simpa using hc

theorem display_bridge (e : V m k D ≃ Fin v) (hd : 2 ≤ D) :
    Nonempty (Display ((bridge e).g X Y) m k X Y) := by
  refine ⟨transport X Y (raw X Y hd) e ?_⟩
  intro i j
  simp [bridge]

end Physical

theorem displays : Displays := by
  intro k m D _ hd
  let _ : Fintype (Physical.V m k D) := Fintype.ofFinite _
  let e := Fintype.equivFin (Physical.V m k D)
  have hpos : 0 < Fintype.card (Physical.V m k D) :=
    Fintype.card_pos_iff.mpr ⟨.site (false,none)⟩
  exact ⟨_, hpos, Physical.bridge e, Physical.middle_bound e,
    fun x y => Physical.display_bridge x y e hd⟩



end MonAlt
