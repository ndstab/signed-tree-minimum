import Tree.Base

namespace Signed
open Finset Sum
variable {A B : Type} [Fintype A] [Fintype B]

def weight (e : A → B → ℤ) : A ⊕ B → A ⊕ B → ℤ
  | inl i, inr y => e i y
  | inr y, inl i => e i y
  | _, _ => 0

/-- A bipartite tree specified by its distances to every target. Each non-target
has a unique predecessor. Each edge changes the distance by exactly one.
The signed sum is specified by recursion along those same predecessors. -/
structure Tree (A B : Type) [Fintype A] [Fintype B] where
  edge : A → B → ℤ
  unit : ∀ i y, edge i y ≠ 0 → edge i y = 1 ∨ edge i y = -1
  len : A ⊕ B → A ⊕ B → ℕ
  val : A ⊕ B → A ⊕ B → ℤ
  lsym : ∀ u v, len u v = len v u
  vsym : ∀ u v, val u v = val v u
  diag : ∀ u, len u u = 0 ∧ val u u = 0
  step : ∀ u v z, weight edge u v ≠ 0 →
    (len u z = len v z + 1 ∧ val u z = weight edge u v + val v z) ∨
    (len v z = len u z + 1 ∧ val v z = weight edge u v + val u z)
  pred : ∀ u z, u ≠ z → ∃! v, weight edge u v ≠ 0 ∧ len u z = len v z + 1

def score2 (T : Tree A B) : ℤ :=
  (∑ i : A, ∑ j : A, |T.val (inl i) (inl j)|) +
  2 * (∑ i : A, ∑ y : B, |T.val (inl i) (inr y)|) +
  (∑ y : B, ∑ z : B, |T.val (inr y) (inr z)|)
end Signed

namespace Signed
def Realized (n w : ℤ) : Prop :=
  ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (T : Tree A B),
    0 < Fintype.card A ∧ Fintype.card A ≤ Fintype.card B ∧
    (Fintype.card A : ℤ) + (Fintype.card B : ℤ) = n ∧ score2 T = 2*w
end Signed
