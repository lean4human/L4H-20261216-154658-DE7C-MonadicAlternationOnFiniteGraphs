import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic

abbrev Edge37448 (v : ℕ) := Fin v → Fin v → Prop

inductive Body37448 (sets : ℕ) : ℕ → Type
  | same {r} (i j : Fin r) : Body37448 sets r
  | adj {r} (i j : Fin r) : Body37448 sets r
  | marked {r} (i : Fin r) (predicate : Fin sets) : Body37448 sets r
  | neg {r} (p : Body37448 sets r) : Body37448 sets r
  | conj {r} (p q : Body37448 sets r) : Body37448 sets r
  | someVertex {r} (p : Body37448 sets (r+1)) : Body37448 sets r

def test37448 {v sets : ℕ} (G : Edge37448 v) (U : Fin sets → Set (Fin v)) :
    {r : ℕ} → Body37448 sets r → (Fin r → Fin v) → Prop
  | _, .same i j, e => e i = e j
  | _, .adj i j, e => G (e i) (e j)
  | _, .marked i s, e => e i ∈ U s
  | _, .neg p, e => ¬ test37448 G U p e
  | _, .conj p q, e => test37448 G U p e ∧ test37448 G U q e
  | _, .someVertex p, e => ∃ x, test37448 G U p (Fin.cases x e)

inductive Prefix37448 : Bool → ℕ → ℕ → Type
  | body {b s} (p : Body37448 s 0) : Prefix37448 b 0 s
  | block {b k s} (n : ℕ) (p : Prefix37448 (!b) k (n+s)) : Prefix37448 b (k+1) s

def truth37448 {v : ℕ} (G : Edge37448 v) :
    {b : Bool} → {k s : ℕ} → Prefix37448 b k s → (Fin s → Set (Fin v)) → Prop
  | _, _, _, .body p, U => test37448 G U p Fin.elim0
  | b, _, _, .block n p, U =>
      let test := fun V : Fin n → Set (Fin v) => truth37448 G p (Fin.addCases V U)
      if b then ∃ V, test V else ∀ V, test V

def wishpool_target_prop : Prop :=
  ∀ k : ℕ, ∃ p : Prefix37448 true (k+1) 0, ∀ q : Prefix37448 true k 0,
    ∃ v : ℕ, 0 < v ∧ ∃ G : Edge37448 v, (∀ i, ¬ G i i) ∧
      (∀ i j, G i j → G j i) ∧ ¬ (truth37448 G p Fin.elim0 ↔ truth37448 G q Fin.elim0)