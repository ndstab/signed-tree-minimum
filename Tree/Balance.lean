import Tree.Routes

/-!
# Balancing the entries and the signs

The discrete supporting line for the quadratic touches at two consecutive
integers. For the signs, a double sum over ordered pairs recovers twice the
number of unordered monochromatic pairs.
-/

namespace Signed

open Finset
open scoped Classical
variable {A : Type}

lemma integer_support (p t : ℤ) :
    2*p*t-p*(p+1) ≤ t*(t-1) := by
  have hn : 0 ≤ (t-p)*(t-p-1) := by
    by_cases h : t ≤ p
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  linarith only [hn]

lemma balance (s : Finset A) (f : A → ℤ) {w : ℤ}
    (hs : 1 ≤ cnt s) (hw : 0 ≤ w) (hf : w ≤ ∑ i ∈ s, f i) :
    E (cnt s) w ≤ ∑ i ∈ s, f i * (f i - 1) ∧
    ((∑ i ∈ s, f i * (f i - 1)) = E (cnt s) w →
      ∀ i ∈ s, f i = w / cnt s ∨ f i = w / cnt s + 1) := by
  let q := w / cnt s
  have hq : 0 ≤ q := Int.ediv_nonneg hw (by omega)
  have lin : E (cnt s) w ≤ ∑ i ∈ s, (2*q*f i - q*(q+1)) := by
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    have hm := mul_le_mul_of_nonneg_left hf (show 0 ≤ 2*q by omega)
    change 2*q*w - cnt s*q*(q+1) ≤ 2*q*(∑ i ∈ s, f i) - cnt s*(q*(q+1))
    linarith only [hm]
  have point : ∀ i ∈ s, 2*q*f i - q*(q+1) ≤ f i*(f i-1) :=
    fun i _ => integer_support q (f i)
  have up := sum_le_sum point
  refine ⟨lin.trans up, ?_⟩
  intro he i hi
  have hi' := (sum_eq_sum_iff_of_le point).mp (le_antisymm up (he.trans_le lin)) i hi
  have hzero : (f i-q)*(f i-q-1) = 0 := by linarith only [hi']
  change f i = q ∨ f i = q+1
  rcases mul_eq_zero.mp hzero with h | h <;> omega

lemma mono_pairs_eq (s : Finset A) (g : A → ℤ)
    (hg : ∀ i ∈ s, g i = 1 ∨ g i = -1) :
    2 * (∑ i ∈ s, ∑ j ∈ s, if i ≠ j ∧ g i = g j then (1:ℤ) else 0) =
      (cnt s - 1)^2 - 1 + (∑ i ∈ s, g i)^2 := by
  have point (i : A) (hi : i ∈ s) (j : A) (hj : j ∈ s) :
      2 * (if i ≠ j ∧ g i = g j then (1:ℤ) else 0) =
        1 + g i * g j - (if i = j then 2 else 0) := by
    by_cases h : i = j
    · subst j
      rcases hg i hi with e | e <;> norm_num [e]
    rcases hg i hi with e | e <;> rcases hg j hj with e' | e' <;> norm_num [h, e, e']
  have row (i : A) (hi : i ∈ s) :
      2 * (∑ j ∈ s, if i ≠ j ∧ g i = g j then (1:ℤ) else 0) =
        cnt s + g i * (∑ j ∈ s, g j) - 2 := by
    rw [mul_sum, sum_congr rfl (point i hi), sum_sub_distrib, sum_add_distrib,
      sum_ite_eq, if_pos hi, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
  rw [mul_sum, sum_congr rfl row, sum_sub_distrib, sum_add_distrib, ← sum_mul,
    sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  unfold cnt
  ring

lemma mono_pairs (s : Finset A) (g : A → ℤ)
    (hg : ∀ i ∈ s, g i = 1 ∨ g i = -1) :
    H (cnt s) ≤ (∑ i ∈ s, ∑ j ∈ s, if i ≠ j ∧ g i = g j then (1:ℤ) else 0) ∧
    ((∑ i ∈ s, ∑ j ∈ s, if i ≠ j ∧ g i = g j then (1:ℤ) else 0) = H (cnt s) →
      |∑ i ∈ s, g i| ≤ 1) := by
  have e := mono_pairs_eq s g hg
  have sq := sq_nonneg (∑ i ∈ s, g i)
  unfold H
  constructor
  · omega
  · intro h
    have le : (∑ i ∈ s, g i)^2 ≤ 1 := by omega
    rw [abs_le]
    constructor <;> nlinarith only [le]

end Signed
