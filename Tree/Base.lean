import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

namespace Signed
def E (k s : ℤ) := 2*(s/k)*s - k*(s/k)*(s/k+1)
def H (k : ℤ) := (k-1)^2 / 2
def F (n k : ℤ) := k*(n-k)+E k (n-k-1)+H k
def P (n : ℤ) := n*n/4
def root (n : ℤ) := (Nat.sqrt n.toNat : ℤ)
def cut (r : ℤ) := 2 + (1-r%2)
def pick (n : ℤ) := if n - root n ^ 2 ≤ cut (root n) then root n else root n + 1
def M (n : ℤ) := if n < 29 then P n else F n (pick n)
def Wins (n k : ℤ) : Prop :=
  (k = root n ∧ n - root n ^ 2 ≤ cut (root n)) ∨
  (k = root n + 1 ∧ (cut (root n) ≤ n - root n ^ 2 ∨ (n = root n ^ 2 ∧ root n % 2 = 1)))
end Signed
