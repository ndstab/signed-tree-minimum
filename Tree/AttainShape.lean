import Tree.Model
import Tree.AttainArithmetic

/-!
A center, one branch vertex for each element of A, and t i leaves
on branch i. The tables here also apply to zero leaf counts.
-/
namespace Signed.TwoLevel
open Sum

variable {A : Type}
abbrev Leaf (t : A → ℕ) := Σ i, Fin (t i)
abbrev Other (t : A → ℕ) := Option (Leaf t)
abbrev Vertex (t : A → ℕ) := A ⊕ Other t

variable [DecidableEq A] {t : A → ℕ}

def edge (c : A → ℤ) (i : A) : Other t → ℤ
  | none => c i
  | some p => if i = p.1 then -c i else 0

def len : Vertex t → Vertex t → ℕ
  | inl i, inl j => if i = j then 0 else 2
  | inl _, inr none | inr none, inl _ => 1
  | inl i, inr (some p) | inr (some p), inl i => if i = p.1 then 1 else 3
  | inr none, inr none => 0
  | inr none, inr (some _) | inr (some _), inr none => 2
  | inr (some p), inr (some q) => if p = q then 0 else if p.1 = q.1 then 2 else 4

def val (c : A → ℤ) : Vertex t → Vertex t → ℤ
  | inl i, inl j => if i = j then 0 else c i + c j
  | inl i, inr none | inr none, inl i => c i
  | inl i, inr (some p) | inr (some p), inl i => if i = p.1 then -c i else c i
  | inr none, inr _ | inr _, inr none => 0
  | inr (some p), inr (some q) => if p = q then 0 else if p.1 = q.1 then -2 * c p.1 else 0

private theorem parent {c : A → ℤ} {i : A} {p : Leaf t}
    (h : edge c i (some p) ≠ 0) : i = p.1 := by
  by_contra hn
  simp [edge, hn] at h

private theorem stepLR {c : A → ℤ} (i : A) (y : Other t) (z : Vertex t)
    (he : edge c i y ≠ 0) :
    (len (inl i) z = len (inr y) z + 1 ∧ val c (inl i) z = edge c i y + val c (inr y) z) ∨
    (len (inr y) z = len (inl i) z + 1 ∧ val c (inr y) z = edge c i y + val c (inl i) z) := by
  cases y with
  | none =>
    rcases z with j|(_|p)
    · by_cases h : i = j <;> simp [len, val, edge, h]
    · simp [len, val, edge]
    · by_cases h : i = p.1 <;> simp [len, val, edge, h]
  | some p =>
    have h : i = p.1 := parent he
    subst i
    rcases z with j|(_|q)
    · by_cases h : p.1 = j
      · subst j; simp [len, val, edge]
      · simp [len, val, edge, h, Ne.symm h]
    · simp [len, val, edge]
    · by_cases hp : p = q
      · subst q; simp [len, val, edge]
      · by_cases h : p.1 = q.1 <;> simp [len, val, edge, hp, h]
        ring

private theorem pred {c : A → ℤ} (hc : ∀ i, c i ≠ 0) (u z : Vertex t) (h : u ≠ z) :
    ∃! v, weight (edge c) u v ≠ 0 ∧ len u z = len v z + 1 := by
  rcases u with i|(_|p)
  · rcases z with j|(_|q)
    · have hne : i ≠ j := by simpa using h
      refine ⟨inr none, by simp [weight, edge, len, hc, hne], ?_⟩
      rintro (l|(_|p)) ⟨he, hl⟩
      · exact (he rfl).elim
      · rfl
      · have hp : i = p.1 := parent he
        simp [len, hne, ← hp, Ne.symm hne] at hl
    · refine ⟨inr none, by simp [weight, edge, len, hc], ?_⟩
      rintro (l|(_|p)) ⟨he, hl⟩
      · exact (he rfl).elim
      · rfl
      · simp [len] at hl
    · by_cases hi : i = q.1
      · refine ⟨inr (some q), by simp [weight, edge, len, hc, hi], ?_⟩
        rintro (l|(_|p)) ⟨he, hl⟩
        · exact (he rfl).elim
        · simp [len, hi] at hl
        · by_cases hp : p = q
          · rw [hp]
          · by_cases h : p.1 = q.1 <;> simp [len, hi, hp, h] at hl
      · refine ⟨inr none, by simp [weight, edge, len, hc, hi], ?_⟩
        rintro (l|(_|p)) ⟨he, hl⟩
        · exact (he rfl).elim
        · rfl
        · have hp : i = p.1 := parent he
          have hpq : p ≠ q := by intro e; exact hi (e ▸ hp)
          simp [len, hi, hpq, ← hp] at hl
  · rcases z with j|(_|q)
    · refine ⟨inl j, by simp [weight, edge, len, hc], ?_⟩
      rintro (l|y) ⟨he, hl⟩
      · by_cases h : l = j
        · rw [h]
        · simp [len, h] at hl
      · exact (he rfl).elim
    · exact (h rfl).elim
    · refine ⟨inl q.1, by simp [weight, edge, len, hc], ?_⟩
      rintro (l|y) ⟨he, hl⟩
      · by_cases h : l = q.1
        · rw [h]
        · simp [len, h] at hl
      · exact (he rfl).elim
  · refine ⟨inl p.1, ⟨by simp [weight, edge, hc], ?_⟩, ?_⟩
    · rcases z with j|(_|q)
      · by_cases hj : p.1 = j
        · subst j; simp [len]
        · simp [len, hj, Ne.symm hj]
      · simp [len]
      · have hpq : p ≠ q := by simpa using h
        by_cases hj : p.1 = q.1 <;> simp [len, hpq, hj]
    · rintro (l|y) ⟨he, -⟩
      · exact congrArg inl (parent he)
      · exact (he rfl).elim

variable [Fintype A]

def tree (t : A → ℕ) (c : A → ℤ) (hc : ∀ i, c i = 1 ∨ c i = -1) :
    Tree A (Other t) where
  edge := edge c
  len := len
  val := val c
  unit := by
    rintro i (_|p) he
    · exact hc i
    · have h : i = p.1 := parent he
      subst i
      rcases hc p.1 with e|e <;> simp [edge, e]
  lsym := by
    rintro (i|(_|p)) (j|(_|q)) <;> simp [len, eq_comm]
  vsym := by
    rintro (i|(_|p)) (j|(_|q)) <;> simp [val, eq_comm, add_comm]
    by_cases h : p.1 = q.1
    · simp [h]
    · simp [h]
  diag := by rintro (i|(_|p)) <;> simp [len, val]
  step := by
    rintro (i|y) (j|w) z h
    · exact (h rfl).elim
    · exact stepLR i w z h
    · exact (stepLR j y z h).symm
    · exact (h rfl).elim
  pred := pred (by intro i; specialize hc i; omega)

end Signed.TwoLevel
