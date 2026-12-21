import Target
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin

namespace MonAlt

def Tower (m : ℕ) : ℕ → Type
  | 0 => Fin m
  | h+1 => Set (Tower m h)

instance towerFinite (m h : ℕ) : Finite (Tower m h) := by
  induction h with
  | zero => rw [Tower]; infer_instance
  | succ h ih => rw [Tower]; infer_instance

abbrev Paint (v s : ℕ) := Fin s → Set (Fin v)

structure Bridge (I : Type) (D v : ℕ) where
  g : I → I → Edge37448 v
  layer : Fin v → ℕ
  bound : ∀ i, layer i ≤ D
  step : ∀ x y i j, g x y i j → layer i ≤ layer j + 1
  left : ∀ x y i j, layer i < D → layer j < D → (g x y i j ↔ g x x i j)
  right : ∀ x y i j, 0 < layer i → 0 < layer j → (g x y i j ↔ g y y i j)
  symm : ∀ x y i j, g x y i j → g x y j i
  irrefl : ∀ x y i, ¬ g x y i i

def Middle {I : Type} {D v : ℕ} (B : Bridge I D v) :=
  {i : Fin v // 0 < B.layer i ∧ B.layer i < D}

def Recognizes (k : ℕ) (p : Prefix37448 true (k+1) 0) : Prop :=
  ∀ m D : ℕ, 0 < m → 2 ≤ D →
    ∃ v : ℕ, 0 < v ∧ ∃ B : Bridge (Tower m (k+1)) D v,
      Nat.card (Middle B) ≤ (D+1) * m ∧
      ∀ x y, truth37448 (B.g x y) p Fin.elim0 ↔ x = y

end MonAlt

namespace MonAlt

variable {I : Type} {D v s n : ℕ} (B : Bridge I D v)

def blend (U W : Paint v s) : Paint v s :=
  fun a => {i | if B.layer i < D then i ∈ U a else i ∈ W a}

@[simp] theorem blend_self (U : Paint v s) : blend B U U = U := by
  funext a
  ext i
  simp [blend]

theorem blend_add (U W : Paint v s) (X Y : Paint v n) :
    blend B (Fin.addCases X U) (Fin.addCases Y W) =
      Fin.addCases (blend B X Y) (blend B U W) := by
  funext a
  refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;> simp [blend]

end MonAlt

namespace MonAlt

def height : ℕ → ℕ → ℕ
  | 0, m => m
  | k+1, m => 2 ^ height k m

theorem count_set (A : Type) [Finite A] : Nat.card (Set A) = 2 ^ Nat.card A := by
  let := Fintype.ofFinite A
  rw [Nat.card_eq_fintype_card, Fintype.card_set, Nat.card_eq_fintype_card]

theorem count_tower (m k : ℕ) : Nat.card (Tower m k) = height k m := by
  induction k with
  | zero => rw [Tower, Nat.card_fin, height]
  | succ k ih => rw [Tower, count_set, ih, height]

theorem height_strict (k : ℕ) : StrictMono (height k) := by
  induction k with
  | zero => exact fun _ _ h => h
  | succ k ih =>
    intro a b h
    rw [height, height]
    exact Nat.pow_lt_pow_right (by decide) (ih h)

theorem height_shift (k m : ℕ) : height k (2 ^ m) = height (k+1) m := by
  induction k with
  | zero => rfl
  | succ k ih =>
    conv => rhs; rw [height]
    rw [height, ih]

theorem square_est (m : ℕ) (hm : 4 ≤ m) : m * m ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hh := Nat.mul_le_mul_right m hm
    rw [Nat.succ_mul, Nat.mul_succ, pow_succ]
    omega

theorem choose_ports (C t : ℕ) : ∃ m : ℕ, 0 < m ∧ C * 2 ^ (t*m) < 2 ^ 2 ^ m := by
  let m := C + t + 4
  have hp : 4 ≤ m := by omega
  have hcm := Nat.mul_le_mul_right m (show C+t+1 ≤ m by omega)
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at hcm
  have ht : C + t*m < 2 ^ m := by
    have := square_est m hp
    omega
  refine ⟨m, by omega, ?_⟩
  calc
    _ ≤ 2 ^ C * 2 ^ (t*m) :=
        Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := C)).le
    _ = 2 ^ (C + t*m) := (pow_add ..).symm
    _ < _ := Nat.pow_lt_pow_right (by decide) ht

end MonAlt

namespace MonAlt

def rank {s : ℕ} : {n : ℕ} → Body37448 s n → ℕ
  | _, .same _ _ | _, .adj _ _ | _, .marked _ _ => 0
  | _, .neg p => rank p
  | _, .conj p q => max (rank p) (rank q)
  | _, .someVertex p => rank p + 1

private abbrev Diagram (s D n : ℕ) :=
  (Fin n → Fin (D+1)) × Set (Fin n × Fin n) × Set (Fin n × Fin n) × Set (Fin n × Fin s)

private def Codes (s D : ℕ) : ℕ → ℕ → Type
  | 0, n => Diagram s D n
  | r+1, n => Diagram s D n × Set (Codes s D r (n+1))

private theorem codesFinite (s D r n : ℕ) : Finite (Codes s D r n) := by
  induction r generalizing n with
  | zero => rw [Codes]; infer_instance
  | succ r ih =>
    have := ih (n+1)
    rw [Codes]
    infer_instance

def FOCode (s D r : ℕ) : Type := Codes s D r 0

instance (s D r : ℕ) : Finite (FOCode s D r) := codesFinite s D r 0

variable {I : Type} {D v s n r : ℕ}

private def diagram (B : Bridge I D v) (x : I) (U : Paint v s)
    (e : Fin n → Fin v) : Diagram s D n :=
  (fun i => ⟨B.layer (e i), Nat.lt_succ_of_le (B.bound _)⟩,
   {ij | e ij.1 = e ij.2}, {ij | B.g x x (e ij.1) (e ij.2)},
   {ia | e ia.1 ∈ U ia.2})

private def describe (B : Bridge I D v) (x : I) (U : Paint v s) :
    (r : ℕ) → {n : ℕ} → (Fin n → Fin v) → Codes s D r n
  | 0, _, e => diagram B x U e
  | r+1, _, e => (diagram B x U e, Set.range fun u => describe B x U r (Fin.cases u e))

def encode (B : Bridge I D v) (r : ℕ) (x : I) (U : Paint v s) : FOCode s D r :=
  describe B x U r (n := 0) Fin.elim0

variable {B : Bridge I D v} {x y : I} {U V : Paint v s} {e f l m : Fin n → Fin v}

private theorem diagEq (hc : describe B x U r l = describe B y V r m) :
    diagram B x U l = diagram B y V m := by
  cases r with
  | zero => exact hc
  | succ r =>
    rw [describe, describe] at hc
    exact congrArg Prod.fst hc

private theorem matchNext (hc : describe B x U (r+1) l = describe B y V (r+1) m)
    (u : Fin v) : ∃ w, describe B x U r (Fin.cases u l) = describe B y V r (Fin.cases w m) := by
  rw [describe, describe] at hc
  have h := congrArg Prod.snd hc
  change Set.range (fun t => describe B x U r (Fin.cases t l)) =
      Set.range (fun t => describe B y V r (Fin.cases t m)) at h
  have hm : describe B x U r (Fin.cases u l) ∈
      Set.range (fun t => describe B y V r (Fin.cases t m)) := h ▸ Set.mem_range_self u
  obtain ⟨w, hw⟩ := hm
  exact ⟨w, hw.symm⟩

-- The auxiliary tuples track the left pebbles. Their remaining slots may be arbitrary.
private def Gap (B : Bridge I D v) (x y : I) (U V : Paint v s) (r : ℕ)
    (e f : Fin n → Fin v) : Prop :=
  ∃ (a b : ℕ) (l m : Fin n → Fin v), b ≤ D ∧ a + 2^r < b ∧
    describe B x U r l = describe B y V r m ∧
    ∀ i, (e i = l i ∧ f i = m i ∧ B.layer (l i) ≤ a ∧ B.layer (m i) ≤ a) ∨
      (e i = f i ∧ b ≤ B.layer (e i))

private theorem Gap.swap (h : Gap B x y U V r e f) : Gap B y x V U r f e := by
  obtain ⟨a,b,l,m,hb,hg,hc,hp⟩ := h
  refine ⟨a,b,m,l,hb,hg,hc.symm,fun i => ?_⟩
  rcases hp i with ⟨he,hf,h1,h2⟩ | ⟨he,h1⟩
  · exact .inl ⟨hf,he,h2,h1⟩
  · exact .inr ⟨he.symm, he ▸ h1⟩

private theorem Gap.move (h : Gap B x y U V (r+1) e f) (u : Fin v) :
    ∃ w, Gap B x y U V r (Fin.cases u e) (Fin.cases w f) := by
  obtain ⟨a,b,l,m,hb,hg,hc,hp⟩ := h
  obtain ⟨w,hw⟩ := matchNext hc u
  have htag : B.layer u = B.layer w := by
    have hh := congrArg (fun d : Diagram s D (n+1) => (d.1 0).val) (diagEq hw)
    simpa only [diagram, Fin.cases_zero] using hh
  rw [Nat.pow_succ] at hg
  by_cases hu : B.layer u + 2^r < b
  · refine ⟨w, max a (B.layer u), b, _, _, hb, by omega, hw, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cases_zero]
      exact .inl ⟨trivial,trivial,by omega,by omega⟩
    · simp only [Fin.cases_succ]
      rcases hp j with ⟨h1,h2,h3,h4⟩ | ht
      · exact .inl ⟨h1,h2,by omega,by omega⟩
      · exact .inr ht
  · refine ⟨u, a, min b (B.layer u), _, _, by omega, by omega, hw, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cases_zero]
      exact .inr ⟨trivial,by omega⟩
    · simp only [Fin.cases_succ]
      rcases hp j with ht | ⟨h1,h2⟩
      · exact .inl ht
      · exact .inr ⟨h1,by omega⟩

private theorem Gap.same (h : Gap B x y U V r e f) (i j : Fin n) :
    e i = e j ↔ f i = f j := by
  obtain ⟨a,b,l,m,_,hg,hc,hp⟩ := h
  have hd := diagEq hc
  have hpow : 0 < (2 : ℕ)^r := Nat.pow_pos (by decide)
  rcases hp i with ⟨ie,if',il,im⟩ | ⟨it,ib⟩ <;>
    rcases hp j with ⟨je,jf',jl,jm⟩ | ⟨jt,jb⟩
  · rw [ie, if', je, jf']
    change (i,j) ∈ (diagram B x U l).2.1 ↔ (i,j) ∈ (diagram B y V m).2.1
    rw [hd]
  · rw [ie, if', ← jt]
    constructor <;> intro hh <;> have := congrArg B.layer hh <;> omega
  · rw [je, jf', ← it]
    constructor <;> intro hh <;> have := congrArg B.layer hh <;> omega
  · rw [it,jt]

private theorem Gap.adj (h : Gap B x y U V r e f) (z : I) (i j : Fin n) :
    B.g x z (e i) (e j) ↔ B.g y z (f i) (f j) := by
  obtain ⟨a,b,l,m,hb,hg,hc,hp⟩ := h
  have hd := diagEq hc
  have hpow : 0 < 2^r := Nat.pow_pos (by decide)
  rcases hp i with ⟨ie,if',il,im⟩ | ⟨it,ib⟩ <;>
    rcases hp j with ⟨je,jf',jl,jm⟩ | ⟨jt,jb⟩
  · rw [ie,if',je,jf',B.left x z _ _ (by omega) (by omega),
      B.left y z _ _ (by omega) (by omega)]
    change (i,j) ∈ (diagram B x U l).2.2.1 ↔ (i,j) ∈ (diagram B y V m).2.2.1
    rw [hd]
  · rw [ie,if',← jt]
    constructor <;> intro hh <;> have := B.step _ _ _ _ (B.symm _ _ _ _ hh) <;> omega
  · rw [je,jf',← it]
    constructor <;> intro hh <;> have := B.step _ _ _ _ hh <;> omega
  · rw [← it,← jt,B.right x z _ _ (by omega) (by omega),
      B.right y z _ _ (by omega) (by omega)]

private theorem Gap.marked (h : Gap B x y U V r e f) (W : Paint v s)
    (hm : ∀ a i, 0 < B.layer i → B.layer i < D → (i ∈ U a ↔ i ∈ V a))
    (i : Fin n) (t : Fin s) :
    e i ∈ blend B U W t ↔ f i ∈ blend B V W t := by
  obtain ⟨a,b,l,m,hb,hg,hc,hp⟩ := h
  have hpow : 0 < (2 : ℕ)^r := Nat.pow_pos (by decide)
  rcases hp i with ⟨ie,if',il,im⟩ | ⟨it,ib⟩
  · rw [ie,if']
    have hl : B.layer (l i) < D := by omega
    have hr : B.layer (m i) < D := by omega
    simp only [blend,Set.mem_ofPred_eq,ite_eq_left hl,ite_eq_left hr]
    change (i,t) ∈ (diagram B x U l).2.2.2 ↔ (i,t) ∈ (diagram B y V m).2.2.2
    rw [diagEq hc]
  · rw [← it]
    by_cases ht : B.layer (e i) < D
    · simp only [blend,Set.mem_ofPred_eq,ite_eq_left ht]
      exact hm t _ (by omega) ht
    · simp only [blend,Set.mem_ofPred_eq,ite_eq_right ht]

private theorem Gap.test (z : I) (W : Paint v s)
    (hm : ∀ a i, 0 < B.layer i → B.layer i < D → (i ∈ U a ↔ i ∈ V a))
    (p : Body37448 s n) (hr : rank p ≤ r) (h : Gap B x y U V r e f) :
    test37448 (B.g x z) (blend B U W) p e ↔ test37448 (B.g y z) (blend B V W) p f := by
  induction p generalizing r with
  | same i j =>
    rw [test37448, test37448]
    exact h.same i j
  | adj i j =>
    rw [test37448, test37448]
    exact h.adj z i j
  | marked i t =>
    rw [test37448, test37448]
    exact h.marked W hm i t
  | neg p ih =>
    rw [rank] at hr
    rw [test37448, test37448]
    exact not_congr (ih hr h)
  | conj p q ihp ihq =>
    rw [rank] at hr
    rw [test37448, test37448]
    exact and_congr (ihp (le_trans (le_max_left _ _) hr) h)
      (ihq (le_trans (le_max_right _ _) hr) h)
  | someVertex p ih =>
    rw [rank] at hr
    cases r with
    | zero => omega
    | succ r =>
      have hs : rank p ≤ r := by omega
      rw [test37448, test37448]
      constructor
      · rintro ⟨u, hu⟩
        obtain ⟨w,hw⟩ := h.move u
        exact ⟨w,(ih hs hw).mp hu⟩
      · rintro ⟨w, hw⟩
        obtain ⟨u,hu⟩ := h.swap.move w
        exact ⟨u,(ih hs hu.swap).mpr hw⟩

theorem glue (B : Bridge I D v) (p : Body37448 s 0) (hD : 2 ^ (rank p) < D)
    (x y z : I) (U V W : Paint v s)
    (hc : encode B (rank p) x U = encode B (rank p) y V)
    (hm : ∀ a i, 0 < B.layer i → B.layer i < D → (i ∈ U a ↔ i ∈ V a)) :
    test37448 (B.g x z) (blend B U W) p Fin.elim0 ↔
      test37448 (B.g y z) (blend B V W) p Fin.elim0 := by
  apply Gap.test z W hm p (le_refl _)
  exact ⟨0,D,Fin.elim0,Fin.elim0,le_refl _,by omega,hc,fun i => Fin.elim0 i⟩

end MonAlt

namespace MonAlt

variable {I : Type} {D v s k n : ℕ} {b : Bool}

def Respects (B : Bridge I D v) (p : Prefix37448 b k s)
    {A : Type} (f : I → Paint v s → A) : Prop :=
  ∀ x y z U V W, f x U = f y V →
    (truth37448 (B.g x z) p (blend B U W) ↔
     truth37448 (B.g y z) p (blend B V W))

def HasCodes (p : Prefix37448 b k s) (D C t : ℕ) : Prop :=
  ∀ (I : Type) (v : ℕ) (B : Bridge I D v),
    ∃ A : Type, Finite A ∧
      Nat.card A ≤ height k (C * 2 ^ (t * Nat.card (Middle B))) ∧
      ∃ f : I → Paint v s → A, Respects B p f

def BaseCodes : Prop :=
  ∀ (s : ℕ) (p : Body37448 s 0) (b : Bool),
    ∃ D C : ℕ, 2 ≤ D ∧ HasCodes (Prefix37448.body (b := b) p) D C s

def extensions {A : Type} (f : I → Paint v (n+s) → A)
    (x : I) (U : Paint v s) : Set A :=
  Set.range fun X : Paint v n => f x (Fin.addCases X U)

theorem match_extension {A : Type} {f : I → Paint v (n+s) → A}
    {x y : I} {U V : Paint v s}
    (he : extensions f x U = extensions f y V) (X : Paint v n) :
    ∃ Y : Paint v n, f x (Fin.addCases X U) = f y (Fin.addCases Y V) := by
  have hw : f x (Fin.addCases X U) ∈ extensions f y V := he ▸ ⟨X, rfl⟩
  obtain ⟨Y, hy⟩ := hw
  exact ⟨Y, hy.symm⟩

theorem respect_block {A : Type} {B : Bridge I D v}
    {p : Prefix37448 (!b) k (n+s)}
    {f : I → Paint v (n+s) → A} (hf : Respects B p f) :
    Respects B (Prefix37448.block (b := b) n p) (extensions f) := by
  intro x y z U V W he
  have move : ∀ (i j : I) (L R : Paint v s),
      extensions f i L = extensions f j R → ∀ X : Paint v n,
      ∃ Y : Paint v n,
        (truth37448 (B.g i z) p (Fin.addCases X (blend B L W)) ↔
         truth37448 (B.g j z) p (Fin.addCases Y (blend B R W))) := by
    intro i j L R h X
    obtain ⟨Y, hY⟩ := match_extension h X
    refine ⟨blend B Y X, ?_⟩
    have h' := hf i j z _ _ (Fin.addCases X W) hY
    rwa [blend_add, blend_add, blend_self] at h'
  rw [truth37448, truth37448]
  dsimp only
  split
  · constructor
    · rintro ⟨X, hx⟩
      obtain ⟨Y, hy⟩ := move x y U V he X
      exact ⟨Y, hy.mp hx⟩
    · rintro ⟨Y, hy⟩
      obtain ⟨X, hx⟩ := move y x V U he.symm Y
      exact ⟨X, hx.mp hy⟩
  · constructor
    · intro h Y
      obtain ⟨X, hx⟩ := move y x V U he.symm Y
      exact hx.mpr (h X)
    · intro h X
      obtain ⟨Y, hy⟩ := move x y U V he X
      exact hy.mpr (h Y)

theorem has_codes (hb : BaseCodes) (p : Prefix37448 b k s) :
    ∃ D C t : ℕ, 2 ≤ D ∧ HasCodes p D C t := by
  induction p with
  | @body b s a =>
    obtain ⟨D,C,hD,h⟩ := hb s a b
    exact ⟨D,C,s,hD,h⟩
  | @block b k s n p ih =>
    obtain ⟨D,C,t,hD,h⟩ := ih
    refine ⟨D,C,t,hD,?_⟩
    intro I v B
    obtain ⟨A,hA,ha,f,hf⟩ := h I v B
    refine ⟨Set A, inferInstance, ?_, extensions f, respect_block hf⟩
    rw [count_set, height]
    exact Nat.pow_le_pow_right (by decide) ha

end MonAlt

namespace MonAlt

def DecidesEq {I : Type} {D v k : ℕ} (B : Bridge I D v)
    (q : Prefix37448 true k 0) : Prop :=
  ∀ x y, truth37448 (B.g x y) q Fin.elim0 ↔ x = y

theorem diagonal {I : Type} {D v k n : ℕ}
    {B : Bridge I D v} {q : Prefix37448 false k (n+0)}
    (h : DecidesEq B (Prefix37448.block (b := true) n q))
    {A : Type} {f : I → Paint v (n+0) → A} (hf : Respects B q f) :
    ∃ j : I → A, Function.Injective j := by
  have good (x : I) : ∃ U : Paint v n,
      truth37448 (B.g x x) q (Fin.addCases U Fin.elim0) := by
    have hx := (h x x).mpr rfl
    rw [truth37448] at hx
    exact hx
  let F := fun x => Classical.choose (good x)
  refine ⟨fun x => f x (Fin.addCases (F x) Fin.elim0), ?_⟩
  intro x y hxy
  have H := hf x y y _ _ (Fin.addCases (F y) Fin.elim0) hxy
  rw [blend_self, blend_add, blend_self] at H
  apply (h x y).mp
  rw [truth37448]
  exact ⟨blend B (F x) (F y), H.mpr (Classical.choose_spec (good y))⟩

theorem lower (hb : BaseCodes) {k : ℕ} (q : Prefix37448 true k 0) :
    ∃ m D : ℕ, 0 < m ∧ 2 ≤ D ∧
      ∀ v (B : Bridge (Tower m (k+1)) D v),
        Nat.card (Middle B) ≤ (D+1)*m → ¬DecidesEq B q := by
  cases q with
  | body p =>
    obtain ⟨D,C,hD,H⟩ := hb 0 p true
    refine ⟨C+1,D,by omega,hD,?_⟩
    intro v B _ heq
    obtain ⟨A,hA,hc,f,hf⟩ := H _ _ B
    have hinj : Function.Injective (fun x => f x Fin.elim0) := by
      intro x y e
      have h := hf x y y Fin.elim0 Fin.elim0 Fin.elim0 e
      rw [blend_self] at h
      exact (heq x y).mp (h.mpr ((heq y y).mpr rfl))
    have hl := Nat.card_le_card_of_injective _ hinj
    rw [count_tower, height, height] at hl
    simp only [height, Nat.zero_mul, pow_zero, mul_one] at hc
    have := Nat.lt_two_pow_self (n := C+1)
    omega
  | @block _ k _ n p =>
    obtain ⟨D,C,t,hD,h⟩ := has_codes hb p
    obtain ⟨m,hm,hlt⟩ := choose_ports C (t * (D+1))
    refine ⟨m,D,hm,hD,?_⟩
    intro v B hmid heq
    obtain ⟨A,hA,hc,f,hf⟩ := h _ _ B
    obtain ⟨j,hj⟩ := diagonal heq hf
    have hl := Nat.card_le_card_of_injective j hj
    rw [count_tower] at hl
    have he : t * Nat.card (Middle B) ≤ t * (D+1) * m := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left t hmid
    have hsmall := (height_strict k) (lt_of_le_of_lt
      (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by decide : 0 < 2) he)) hlt)
    rw [height_shift, height_shift] at hsmall
    exact (not_lt_of_ge (hl.trans hc)) hsmall

end MonAlt

namespace MonAlt

theorem base_codes : BaseCodes := by
  intro s p b
  let D := 2 ^ rank p + 2
  let T := FOCode s D (rank p)
  refine ⟨D,Nat.card T,Nat.le_add_left _ _,?_⟩
  intro I v B
  have : Finite (Middle B) := by unfold Middle; infer_instance
  have : Finite T := by unfold T; infer_instance
  let A := T × Set (Fin s × Middle B)
  let f : I → Paint v s → A := fun x U =>
    (encode B (rank p) x U, {a | a.2.val ∈ U a.1})
  refine ⟨A, inferInstance, ?_, f, ?_⟩
  · unfold A
    rw [Nat.card_prod, count_set, Nat.card_prod, Nat.card_fin, height]
  · intro x y z U V W h
    rw [truth37448, truth37448]
    apply glue B p (by unfold D; omega) x y z U V W (congrArg Prod.fst h)
    intro a i hi hj
    exact Set.ext_iff.mp (congrArg Prod.snd h) (a, ⟨i,hi,hj⟩)

end MonAlt
