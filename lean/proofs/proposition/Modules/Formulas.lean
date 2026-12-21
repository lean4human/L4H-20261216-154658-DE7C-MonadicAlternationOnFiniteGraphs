import Bounds

namespace MonAlt

def tag (_k : ℕ) (b : Bool) (h : ℕ) : ℕ := if b then 2*h+3 else 2*h+2

variable {V : Type}

def Leaf (G : V → V → Prop) (x : V) := ∃ y, ∀ z, G x z ↔ z = y

def Tag (G : V → V → Prop) (n : ℕ) (x : V) : Prop :=
  ∃ f : Fin n → V, Function.Injective f ∧ ∀ y, (G x y ∧ Leaf G y) ↔ ∃ i, f i = y

def Wire (G : V → V → Prop) (k : ℕ) (x : V) : Prop :=
  Tag G 0 x ∨ Tag G (tag k false 0) x ∨ Tag G (tag k true 0) x

def Routed (G : V → V → Prop) (k : ℕ) (C : Set V) : Prop :=
  ∀ x y, Wire G k x → Wire G k y → G x y → (x ∈ C ↔ y ∈ C)

structure Display (G : V → V → Prop) (m k : ℕ) (X Y : Tower m (k+1)) where
  atom : Bool → (h : ℕ) → h ≤ k → Tower m h → V
  root : Bool → V
  atom_tag : ∀ b h (a : h ≤ k) z, Tag G (tag k b h) z ↔ ∃ i, atom b h a i = z
  root_tag : ∀ b z, Tag G (tag k b (k+1)) z ↔ z = root b
  incidence : ∀ b h (a : h+1 ≤ k) (i : Tower m h) (u : Tower m (h+1)),
    G (atom b (h+1) a u) (atom b h (Nat.le_of_succ_le a) i) ↔ i ∈ (show Set (Tower m h) from u)
  top : ∀ b (i : Tower m k), G (root b) (atom b k le_rfl i) ↔
    i ∈ (show Set (Tower m k) from if b then Y else X)
  cross : ∀ C, Routed G k C → ∀ i, atom false 0 (Nat.zero_le k) i ∈ C ↔
    atom true 0 (Nat.zero_le k) i ∈ C
  route : ∀ S : Set (Tower m 0), ∃ C, Routed G k C ∧
    ∀ b i, atom b 0 (Nat.zero_le k) i ∈ C ↔ i ∈ S

def Displays : Prop :=
  ∀ k m D : ℕ, 0 < m → 2 ≤ D →
    ∃ v : ℕ, 0 < v ∧ ∃ B : Bridge (Tower m (k+1)) D v,
      Nat.card (Middle B) ≤ (D+1) * m ∧
      ∀ x y, Nonempty (Display (B.g x y) m k x y)

end MonAlt

namespace MonAlt.Upper
open Body37448

variable {v s r : ℕ} {G : Edge37448 v} {U : Paint v s} {e : Fin r → Fin v}

def im (p q : Body37448 s r) := neg (conj p (neg q))
def bi (p q : Body37448 s r) := conj (im p q) (im q p)
def ds (p q : Body37448 s r) := neg (conj (neg p) (neg q))
def allV (p : Body37448 s (r+1)) := neg (someVertex (neg p))
def topF : Body37448 s r := allV (same 0 0)

@[simp] theorem im_ok (p q : Body37448 s r) :
    test37448 G U (im p q) e ↔ (test37448 G U p e → test37448 G U q e) := by
  simp [im, test37448]

@[simp] theorem bi_ok (p q : Body37448 s r) :
    test37448 G U (bi p q) e ↔ (test37448 G U p e ↔ test37448 G U q e) := by
  simp only [bi, test37448, im_ok, iff_iff_implies_and_implies]

@[simp] theorem ds_ok (p q : Body37448 s r) :
    test37448 G U (ds p q) e ↔ (test37448 G U p e ∨ test37448 G U q e) := by
  simp only [ds, test37448]
  constructor
  · intro h
    by_cases hp : test37448 G U p e
    · exact Or.inl hp
    · exact Or.inr (by_contra fun hq => h ⟨hp,hq⟩)
  · exact fun h hn => h.elim hn.1 hn.2

@[simp] theorem allV_ok (p : Body37448 s (r+1)) :
    test37448 G U (allV p) e ↔ ∀ x, test37448 G U p (Fin.cases x e) := by
  simp [allV, test37448]

@[simp] theorem topF_ok : test37448 G U topF e := by simp [topF, test37448]

def bigAnd : (n : ℕ) → (Fin n → Body37448 s r) → Body37448 s r
  | 0, _ => topF
  | n+1, p => conj (p 0) (bigAnd n (fun i => p i.succ))

theorem bigAnd_ok (n : ℕ) (p : Fin n → Body37448 s r) :
    test37448 G U (bigAnd n p) e ↔ ∀ i, test37448 G U (p i) e := by
  induction n with
  | zero => simp [bigAnd]
  | succ n ih =>
    rw [bigAnd, test37448, ih]
    exact ⟨fun h i => Fin.cases h.1 h.2 i, fun h => ⟨h _, fun _ => h _⟩⟩

def bigOr (n : ℕ) (p : Fin n → Body37448 s r) :=
  neg (bigAnd n (fun i => neg (p i)))

theorem bigOr_ok (n : ℕ) (p : Fin n → Body37448 s r) :
    test37448 G U (bigOr n p) e ↔ ∃ i, test37448 G U (p i) e := by
  simp [bigOr, bigAnd_ok, test37448]

-- Bind n vertices, shifting both the old variable slots and the accumulated witnesses.
def bindV {t : ℕ} : (n : ℕ) → {d : ℕ} → (Fin t → Fin d) →
    (∀ c, (Fin t → Fin c) → (Fin n → Fin c) → Body37448 s c) → Body37448 s d
  | 0, d, f, p => p d f Fin.elim0
  | n+1, _, f, p => someVertex (bindV (t := t+1) n (Fin.cases 0 (fun i => (f i).succ))
      (fun c g a => p c (fun i => g i.succ) (Fin.cases (g 0) a)))

theorem bindV_ok {t : ℕ} (n : ℕ) (f : Fin t → Fin r)
    (p : ∀ c, (Fin t → Fin c) → (Fin n → Fin c) → Body37448 s c)
    (P : (Fin t → Fin v) → (Fin n → Fin v) → Prop)
    (hp : ∀ c g a (z : Fin c → Fin v), test37448 G U (p c g a) z ↔ P (z ∘ g) (z ∘ a)) :
    test37448 G U (bindV n f p) e ↔ ∃ a, P (e ∘ f) a := by
  induction n generalizing t r with
  | zero =>
    rw [bindV, hp]
    exact ⟨fun h => ⟨_,h⟩, fun ⟨a,h⟩ => Subsingleton.elim a (e ∘ Fin.elim0) ▸ h⟩
  | succ n ih =>
    rw [bindV, test37448]
    have H (x : Fin v) := ih (e := Fin.cases x e)
      (t := t+1) (Fin.cases 0 (fun i => (f i).succ))
      (fun c g a => p c (fun i => g i.succ) (Fin.cases (g 0) a))
      (fun g a => P (fun i => g i.succ) (Fin.cases (g 0) a)) (by
        intro c g a z
        rw [hp]
        have E : z ∘ Fin.cases (g 0) a = Fin.cases (z (g 0)) (z ∘ a) := by
          funext i
          cases i using Fin.cases <;> simp
        rw [E]
        rfl)
    simp only [H, Function.comp_apply, Fin.cases_zero, Fin.cases_succ]
    constructor
    · rintro ⟨x,a,h⟩
      exact ⟨fun i => Fin.cases (motive := fun _ => Fin v) x a i,h⟩
    · rintro ⟨a,h⟩
      refine ⟨a 0, fun i => a i.succ, ?_⟩
      have ha : Fin.cases (a 0) (fun i => a i.succ) = a := by
        funext i
        cases i using Fin.cases <;> simp
      rw [ha]
      exact h

def leafF (x : Fin r) : Body37448 s r :=
  someVertex (allV (bi (adj x.succ.succ 0) (same 0 (Fin.succ 0))))

theorem leafF_ok (x : Fin r) : test37448 G U (leafF x) e ↔ Leaf G (e x) := by
  simp only [leafF, test37448, allV_ok, bi_ok, Fin.cases_succ, Fin.cases_zero, Leaf]

def tagF (n : ℕ) (x : Fin r) : Body37448 s r :=
  bindV n (fun _ : Fin 1 => x) fun _ g f =>
    conj (bigAnd n fun i => bigAnd n fun j => if i = j then topF else neg (same (f i) (f j)))
      (allV (bi (conj (adj (g 0).succ 0) (leafF 0)) (bigOr n fun i => same (f i).succ 0)))

theorem tagF_ok (n : ℕ) (x : Fin r) :
    test37448 G U (tagF n x) e ↔ Tag G n (e x) := by
  unfold tagF
  refine bindV_ok n _ _ (fun g f => Function.Injective f ∧
    ∀ y, (G (g 0) y ∧ Leaf G y) ↔ ∃ i, f i = y) ?_
  intro c g a z
  simp only [test37448, bigAnd_ok, allV_ok, bi_ok, leafF_ok, bigOr_ok,
    Fin.cases_succ, Fin.cases_zero, Function.comp_apply]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h i j he
    by_cases hij : i = j
    · exact hij
    · exact (show z (a i) ≠ z (a j) by simpa [hij,test37448] using h i j) he |>.elim
  · intro h i j
    split
    · exact topF_ok
    · rw [test37448, test37448]
      rename_i hne
      exact fun he => hne (h he)

def wireF (k : ℕ) (x : Fin r) : Body37448 s r :=
  ds (tagF 0 x) (ds (tagF (tag k false 0) x) (tagF (tag k true 0) x))

theorem wireF_ok (k : ℕ) (x : Fin r) :
    test37448 G U (wireF k x) e ↔ Wire G k (e x) := by
  simp only [wireF, ds_ok, tagF_ok, Wire]

def routedF (k : ℕ) (C : Fin s) : Body37448 s 0 :=
  allV (allV (im (wireF k 1) (im (wireF k 0)
    (im (adj 1 0) (bi (marked 1 C) (marked 0 C))))))

theorem routedF_ok (k : ℕ) (C : Fin s) :
    test37448 G U (routedF k C) Fin.elim0 ↔ Routed G k (U C) := by
  simp only [routedF, allV_ok, im_ok, bi_ok, wireF_ok, test37448, Routed]
  rfl

end MonAlt.Upper

namespace MonAlt.Upper
open Body37448 Prefix37448

variable {v s t r n : ℕ} {G : Edge37448 v} {U : Paint v s} {e : Fin r → Fin v}

def shiftSet (f : Fin s → Fin t) : {r : ℕ} → Body37448 s r → Body37448 t r
  | _, .same i j => .same i j
  | _, .adj i j => .adj i j
  | _, .marked i j => .marked i (f j)
  | _, .neg p => .neg (shiftSet f p)
  | _, .conj p q => .conj (shiftSet f p) (shiftSet f q)
  | _, .someVertex p => .someVertex (shiftSet f p)

theorem shiftSet_ok (f : Fin s → Fin t) (p : Body37448 s r) (W : Paint v t)
    (hf : ∀ i, W (f i) = U i) :
    test37448 G W (shiftSet f p) e ↔ test37448 G U p e := by
  induction p with
  | same | adj => rfl
  | marked i j => simp only [shiftSet, test37448, hf]
  | neg p ih => simp only [shiftSet, test37448, ih]
  | conj p q ih jh => simp only [shiftSet, test37448, ih, jh]
  | someVertex p ih => simp only [shiftSet, test37448, ih]

variable {b : Bool} {h : ℕ}

def dual : {b : Bool} → {h s : ℕ} → Prefix37448 b h s → Prefix37448 (!b) h s
  | _, _, _, .body p => .body (neg p)
  | _, _, _, .block n p => .block n (dual p)

theorem dual_ok (p : Prefix37448 b h s) :
    truth37448 G (dual p) U ↔ ¬ truth37448 G p U := by
  induction p with
  | body p => rfl
  | @block b h s n p ih =>
    cases b <;> simp [dual, truth37448, ih]

def guardF : {b : Bool} → {h s : ℕ} → Body37448 s 0 → Prefix37448 b h s → Prefix37448 b h s
  | _, _, _, a, .body p => .body (conj a p)
  | _, _, _, a, .block n p => .block n (guardF (shiftSet (Fin.natAdd n) a) p)

theorem guardF_ok (a : Body37448 s 0) (p : Prefix37448 b h s) :
    truth37448 G (guardF a p) U ↔ test37448 G U a Fin.elim0 ∧ truth37448 G p U := by
  induction p with
  | body => rfl
  | @block b h s n p ih =>
    have H (V : Paint v n) : truth37448 G
        (guardF (shiftSet (Fin.natAdd n) a) p) (Fin.addCases V U) ↔
        test37448 G U a Fin.elim0 ∧ truth37448 G p (Fin.addCases V U) := by
      rw [ih, shiftSet_ok (U := U) _ _ _ (by intro i; simp)]
    cases b
    · simp only [guardF, truth37448, Bool.false_eq_true, ite_false, H]
      exact ⟨fun h => ⟨(h (fun _ => ∅)).1, fun V => (h V).2⟩, fun h V => ⟨h.1, h.2 V⟩⟩
    · simp only [guardF, truth37448, ite_true, H]
      exact ⟨fun ⟨V,h₁,h₂⟩ => ⟨h₁,V,h₂⟩, fun ⟨h₁,V,h₂⟩ => ⟨V,h₁,h₂⟩⟩

abbrev Sel (s : ℕ) := Option (Fin s)

def selF (k : ℕ) (b : Bool) (S : Sel s) (i : Fin r) : Body37448 s r :=
  match S with
  | none => tagF (tag k b (k+1)) i
  | some j => marked i j

def Pins (G : Edge37448 v) (U : Paint v s) (k : ℕ) (b : Bool) (S : Sel s) (z : Fin v) :=
  ∀ x, (match S with
    | none => Tag G (tag k b (k+1)) x
    | some j => x ∈ U j) ↔ x = z

variable {k : ℕ} {S : Sel s} {z : Fin v}

theorem selF_ok (hz : Pins G U k b S z) (i : Fin r) :
    test37448 G U (selF k b S i) e ↔ e i = z := by
  cases S
  · rw [selF,tagF_ok]
    exact hz _
  · rw [selF,test37448]
    exact hz _

theorem pins_shift (hz : Pins G U k b S z) (V : Paint v n) :
    Pins G (Fin.addCases V U) k b (S.map (Fin.natAdd n)) z := by
  cases S
  · exact hz
  · intro x
    simpa [Pins] using hz x

def singleF (t : ℕ) (i : Fin s) : Body37448 s 0 :=
  someVertex (conj (tagF t 0) (allV (bi (marked 0 i) (same 0 1))))

theorem singleF_ok (t : ℕ) (i : Fin s) :
    test37448 G U (singleF t i) Fin.elim0 ↔
      ∃ x, Tag G t x ∧ ∀ z, z ∈ U i ↔ z = x := by
  simp only [singleF, test37448, tagF_ok, allV_ok, bi_ok]
  rfl

def atSel (k : ℕ) (b : Bool) (S : Sel s) (i : Fin r) : Body37448 s r :=
  someVertex (conj (selF k b S 0) (adj 0 i.succ))

theorem atSel_ok (hz : Pins G U k b S z) (i : Fin r) :
    test37448 G U (atSel k b S i) e ↔ G z (e i) := by
  simp [atSel, test37448, selF_ok hz]

def hit (k : ℕ) (b : Bool) (S : Sel s) (j : Fin s) : Body37448 s 0 :=
  someVertex (conj (marked 0 j) (atSel k b S 0))

theorem hit_ok (hz : Pins G U k b S z) {j : Fin s} {w : Fin v}
    (hw : Pins G U k b (some j) w) :
    test37448 G U (hit k b S j) Fin.elim0 ↔ G z w := by
  change ∀ x, x ∈ U j ↔ x = w at hw
  simp [hit, test37448, hw, atSel_ok hz]

def readsF (k : ℕ) (b : Bool) (S : Sel s) (j : Fin s) : Body37448 s 0 :=
  allV (im (tagF (tag k b 0) 0) (bi (atSel k b S 0) (marked 0 j)))

theorem readsF_ok (hz : Pins G U k b S z) (j : Fin s) :
    test37448 G U (readsF k b S j) Fin.elim0 ↔
      ∀ x, Tag G (tag k b 0) x → (G z x ↔ x ∈ U j) := by
  simp only [readsF, allV_ok, im_ok, tagF_ok, bi_ok, atSel_ok hz, test37448]
  rfl

end MonAlt.Upper

namespace MonAlt.Upper
open Body37448 Prefix37448

variable {v m k s h : ℕ} {G : Edge37448 v} {U : Paint v s}
  {X Y : Tower m (k+1)} {b : Bool} {L R : Sel s} {z w : Fin v}

def Value (d : Display G m k X Y) (b : Bool) (a : h ≤ k) (z : Fin v)
    (A : Set (Tower m h)) := ∀ i, G z (d.atom b h a i) ↔ i ∈ A

def checkBits (k : ℕ) (L R : Sel s) (c : Fin s) : Body37448 s 0 :=
  conj (routedF k c) (conj (readsF k false L c) (readsF k true R c))

theorem read_bits {d : Display G m k X Y} {A : Set (Tower m 0)}
    (hz : Pins G U k b L z) (ha : Value d b (Nat.zero_le k) z A) (c : Fin s) :
    test37448 G U (readsF k b L c) Fin.elim0 ↔
    ∀ i, (i ∈ A ↔ d.atom b 0 (Nat.zero_le k) i ∈ U c) := by
  rw [readsF_ok hz]
  constructor
  · intro h i
    exact (ha i).symm.trans (h _ ((d.atom_tag b 0 _ _).mpr ⟨i,rfl⟩))
  · intro h x hx
    obtain ⟨i,rfl⟩ := (d.atom_tag b 0 (Nat.zero_le k) _).mp hx
    exact (ha i).trans (h i)

def pick (k h : ℕ) (L R : Sel s) (i j : Fin s) : Body37448 s 0 :=
  conj (singleF (tag k false h) i) (conj (singleF (tag k true h) j)
    (neg (bi (hit k false L i) (hit k true R j))))

theorem pick_ok {d : Display G m k X Y} {a : h ≤ k} {A B : Set (Tower m h)}
    (hz : Pins G U k false L z) (hw : Pins G U k true R w)
    (ha : Value d false a z A) (hb : Value d true a w B) (i j : Fin s) :
    test37448 G U (pick k h L R i j) Fin.elim0 ↔
      ∃ x y, Pins G U k false (some i) (d.atom false h a x) ∧
        Pins G U k true (some j) (d.atom true h a y) ∧ ¬ (x ∈ A ↔ y ∈ B) := by
  simp only [pick, test37448, singleF_ok, bi_ok]
  constructor
  · rintro ⟨⟨l,hl,il⟩,⟨r,hr,jr⟩,hne⟩
    obtain ⟨x,rfl⟩ := (d.atom_tag false h a _).mp hl
    obtain ⟨y,rfl⟩ := (d.atom_tag true h a _).mp hr
    have il' : Pins G U k false (some i) (d.atom false h a x) := il
    have jr' : Pins G U k true (some j) (d.atom true h a y) := jr
    rw [hit_ok hz il', hit_ok hw jr', ha x, hb y] at hne
    exact ⟨x,y,il,jr,hne⟩
  · rintro ⟨x,y,il,jr,hne⟩
    refine ⟨⟨_,(d.atom_tag false h a _).mpr ⟨x,rfl⟩,il⟩,
      ⟨_,(d.atom_tag true h a _).mpr ⟨y,rfl⟩,jr⟩,?_⟩
    rw [hit_ok hz il, hit_ok hw jr, ha x, hb y]
    exact hne

def aSlot (s : ℕ) : Fin (3+s) := Fin.castAdd s (0 : Fin 3)
def bSlot (s : ℕ) : Fin (3+s) := Fin.castAdd s (1 : Fin 3)
def cSlot (s : ℕ) : Fin (3+s) := Fin.castAdd s (2 : Fin 3)

def pickUp (k h : ℕ) (L R : Sel s) :=
  pick k h (L.map (Fin.natAdd 3)) (R.map (Fin.natAdd 3)) (aSlot s) (bSlot s)

-- A disagreement is witnessed by equal elements at the previous level.
-- The third set carries a common bit vector for the bottom comparison.
def eqF (k : ℕ) : (h : ℕ) → {s : ℕ} → Sel s → Sel s → Fin s → Prefix37448 false h s
  | 0, _, L, R, c => body (checkBits k L R c)
  | h+1, s, L, R, _ => dual (b := true) (block 3 (guardF (pickUp k (h+1) L R)
      (eqF k h (some (aSlot s)) (some (bSlot s)) (cSlot s))))

def Supply (d : Display G m k X Y) : {h : ℕ} → Set (Tower m h) → Set (Fin v) → Prop
  | 0, A, C => Routed G k C ∧ ∀ b i, d.atom b 0 (Nat.zero_le k) i ∈ C ↔ i ∈ A
  | _+1, _, _ => True

theorem supply_ex (d : Display G m k X Y) (A : Set (Tower m h)) : ∃ C, Supply d A C := by
  cases h with
  | zero => exact d.route A
  | succ => exact ⟨∅,True.intro⟩

def Spec (h : ℕ) := ∀ {v m k s : ℕ} {G : Edge37448 v} {U : Paint v s}
  {X Y : Tower m (k+1)} {L R : Sel s} {z w : Fin v}
  {d : Display G m k X Y} {a : h ≤ k} {A B : Set (Tower m h)},
  Pins G U k false L z → Pins G U k true R w →
  Value d false a z A → Value d true a w B → ∀ c,
    (truth37448 G (eqF k h L R c) U → A = B) ∧
    (A = B → Supply d A (U c) → truth37448 G (eqF k h L R c) U)

theorem spec_zero : Spec 0 := by
  intro v m k s G U X Y L R z w d a A B hz hw ha hb c
  simp only [eqF, truth37448, checkBits, test37448, routedF_ok,
    read_bits hz ha, read_bits hw hb, Supply]
  constructor
  · rintro ⟨hr,h1,h2⟩
    exact Set.ext fun i => (h1 i).trans ((d.cross _ hr i).trans (h2 i).symm)
  · rintro rfl ⟨hr,hs⟩
    exact ⟨hr, fun i => (hs false i).symm, fun i => (hs true i).symm⟩

theorem values_down (d : Display G m k X Y) (a : h+1 ≤ k) (b : Bool) (x : Tower m (h+1)) :
    Value d b (Nat.le_of_succ_le a) (d.atom b (h+1) a x) (show Set (Tower m h) from x) :=
  fun i => d.incidence b h a i x

theorem slots (U : Paint v s) (l r : Fin v) (C : Set (Fin v)) :
    ∃ V : Paint v 3, Pins G (Fin.addCases V U) k false (some (aSlot s)) l ∧
      Pins G (Fin.addCases V U) k true (some (bSlot s)) r ∧
      Fin.addCases V U (cSlot s) = C := by
  let V : Paint v 3 := fun i => if i = 0 then {l} else if i = 1 then {r} else C
  refine ⟨V, ?_, ?_, ?_⟩
  · intro x
    simp [aSlot,V]
  · intro x
    simp [bSlot,V]
  · simp [cSlot,V]

theorem spec_step (ih : Spec h) : Spec (h+1) := by
  intro v m k s G U X Y L R z w d a A B hz hw ha hb c
  rw [eqF,dual_ok,truth37448]
  simp only [ite_true, guardF_ok]
  constructor
  · intro ht
    apply Set.ext
    intro x
    by_contra hbad
    obtain ⟨C,hC⟩ := supply_ex d (show Set (Tower m h) from x)
    obtain ⟨V,hl,hr,hcol⟩ := slots (G := G) (k := k) U
      (d.atom false (h+1) a x) (d.atom true (h+1) a x) C
    refine ht ⟨V, ?_, ?_⟩
    · exact (pick_ok (pins_shift hz V) (pins_shift hw V) ha hb _ _).mpr ⟨x,x,hl,hr,hbad⟩
    · apply (ih hl hr (values_down d a false x) (values_down d a true x) (cSlot s)).2 rfl
      rw [hcol]
      exact hC
  · rintro rfl _ ⟨V,hg,he⟩
    obtain ⟨x,y,hx,hy,hne⟩ :=
      (pick_ok (pins_shift hz V) (pins_shift hw V) ha hb _ _).mp hg
    have heq : x = y := (ih hx hy (values_down d a false x) (values_down d a true y)
      (cSlot s)).1 he
    exact hne (heq ▸ Iff.rfl)

theorem spec (h : ℕ) : Spec h := by
  induction h with
  | zero => exact spec_zero
  | succ _ ih => exact spec_step ih

def sentence (k : ℕ) : Prefix37448 true (k+1) 0 :=
  block 1 (eqF k k none none 0)

theorem sentence_ok (d : Display G m k X Y) :
    truth37448 G (sentence k) Fin.elim0 ↔ X = Y := by
  let A : Set (Tower m k) := X
  let B : Set (Tower m k) := Y
  have ha : Value d false le_rfl (d.root false) A := fun i => d.top false i
  have hb : Value d true le_rfl (d.root true) B := fun i => d.top true i
  have hh (V : Paint v 1) := spec k
    (U := Fin.addCases V (Fin.elim0 : Paint v 0)) (L := none) (R := none)
    (d.root_tag false) (d.root_tag true) ha hb 0
  rw [sentence,truth37448,ite_eq_left rfl]
  constructor
  · exact fun ⟨V,hV⟩ => (hh V).1 hV
  · intro hxy
    obtain ⟨C,hC⟩ := supply_ex d A
    refine ⟨fun _ => C, (hh _).2 hxy ?_⟩
    exact hC

end MonAlt.Upper

namespace MonAlt

theorem upper (hd : Displays) (k : ℕ) : ∃ p, Recognizes k p := by
  refine ⟨Upper.sentence k, ?_⟩
  intro m D hm hD
  obtain ⟨v,hv,B,hM,hB⟩ := hd k m D hm hD
  refine ⟨v,hv,B,hM,?_⟩
  intro x y
  obtain ⟨d⟩ := hB x y
  exact Upper.sentence_ok d



end MonAlt
