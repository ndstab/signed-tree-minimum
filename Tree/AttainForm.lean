import Tree.Routes

/-! Intrinsic statements of the two-level shape and unsigned isomorphism. -/

namespace Signed
open Finset
open scoped Classical
variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

/-- One center, one parent per leaf, opposite signs along every center-to-leaf
path, and balanced central signs and branch sizes. -/
def StarShape (T : Tree A B) : Prop :=
  ∃ o : B, (∀ i, T.edge i o ≠ 0) ∧
    (∀ y : B, y ≠ o → ∃! i, T.edge i y ≠ 0) ∧
    (∀ i y, y ≠ o → T.edge i y ≠ 0 → T.edge i y = - T.edge i o) ∧
    |∑ i, T.edge i o| ≤ 1 ∧
    ∀ i, let t := (↑(univ.filter fun y => T.edge i y ≠ 0).card : ℤ) - 1
         t = (size B - 1) / size A ∨ t = (size B - 1) / size A + 1

/-- Isomorphism of the underlying trees. The map can exchange the sides. -/
def UnsignedIso (T : Tree A B) (U : Tree C D) : Prop :=
  ∃ e : (A ⊕ B) ≃ (C ⊕ D), ∀ u v, weight T.edge u v ≠ 0 ↔ weight U.edge (e u) (e v) ≠ 0

end Signed
