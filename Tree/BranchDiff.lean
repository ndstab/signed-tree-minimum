import Tree.Base

/-!
# Comparing consecutive branch counts

We use the linear expressions in the balanced-square formula directly. For fixed
branch count the cost is the maximum of these affine functions of the order.
This gives a global upper bound on the forward difference in the branch count
without needing an auxiliary recurrence in the order.
-/

namespace Signed

namespace Branch

/-- Linear expression for the cost on the interval with quotient
`q = (n - 1) / k`. The corresponding leaf quotient is `q - 1`. -/
def T (n k q : ℤ) := k * (n - k) + 2 * (q - 1) * (n - k - 1) - k * (q - 1) * q + H k

lemma exact_T {n k q : ℤ} (hk : 1 ≤ k)
    (lo : k * q ≤ n - 1) (hi : n - 1 < k * (q + 1)) : F n k = T n k q := by
  have pos : 0 < k := by omega
  have h₁ : q - 1 ≤ (n - k - 1) / k := (Int.le_ediv_iff_mul_le pos).2 (by linarith)
  have h₂ : ¬ q ≤ (n - k - 1) / k := by
    rw [Int.le_ediv_iff_mul_le pos]
    linarith
  have h : (n - k - 1) / k = q - 1 := by omega
  unfold F E T
  rw [h]
  ring

lemma active_T (n : ℤ) {k : ℤ} (hk : 1 ≤ k) :
    ∃ q, k * q ≤ n - 1 ∧ n - 1 < k * (q + 1) ∧ F n k = T n k q := by
  let q := (n - 1) / k
  have pos : 0 < k := by omega
  have lo : k * q ≤ n - 1 := by
    rw [mul_comm]
    exact (Int.le_ediv_iff_mul_le pos).1 (le_refl _)
  have hi : n - 1 < k * (q + 1) := by
    rw [mul_comm]
    exact lt_of_not_ge (fun h => (show ¬ q + 1 ≤ q by omega) ((Int.le_ediv_iff_mul_le pos).2 h))
  exact ⟨q, lo, hi, exact_T hk lo hi⟩

lemma lower_T (n p : ℤ) {k : ℤ} (hk : 1 ≤ k) : T n k p ≤ F n k := by
  obtain ⟨q, lo, hi, eq⟩ := active_T n hk
  rw [eq, ← sub_nonneg]
  have h : T n k q - T n k p = (q - p) * (2 * (n - 1) - k * (q + p + 1)) := by
    unfold T
    ring
  rw [h]
  rcases lt_trichotomy q p with h' | h' | h'
  · refine mul_nonneg_of_nonpos_of_nonpos (by omega) ?_
    have ht := mul_le_mul_of_nonneg_left (show 2 * (q + 1) ≤ q + p + 1 by omega)
      (show 0 ≤ k by omega)
    linarith
  · simp [h']
  · refine mul_nonneg (by omega) ?_
    have ht := mul_le_mul_of_nonneg_left (show q + p + 1 ≤ 2 * q by omega)
      (show 0 ≤ k by omega)
    linarith

lemma H_succ (k : ℤ) : H (k + 1) = H k + (k - k % 2) := by
  have h : ∃ t : ℤ, k = 2 * t ∨ k = 2 * t + 1 := ⟨k / 2, by omega⟩
  obtain ⟨t, rfl | rfl⟩ := h <;> unfold H <;> ring_nf <;> omega

/-- Universal upper bound on the forward difference. -/
lemma diff_upper (n : ℤ) {k : ℤ} (hk : 1 ≤ k) :
    F n (k + 1) - F n k ≤ k ^ 2 + cut k - n := by
  obtain ⟨q, _, _, eq⟩ := active_T n (show 1 ≤ k + 1 by omega)
  have h := lower_T n (q + 1) hk
  have hp : 0 ≤ (q - k) * (q - k + 1) := by
    by_cases hq : k ≤ q
    · exact mul_nonneg (by omega) (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  unfold T at eq h
  unfold cut
  linarith only [H_succ k, h, eq, hp]

/-- On the strict lower side of the square both possible linear expressions
at the next branch count give necessary conditions for a nonpositive difference.
Together these force the excluded endpoint. -/
lemma diff_below {n k : ℤ} (hk : 1 ≤ k) (hkn : 2 * (k + 1) ≤ n) (hn : n < k ^ 2) :
    F n k < F n (k + 1) := by
  obtain ⟨q, lo, hi, eq⟩ := active_T n hk
  have hq : 2 ≤ q := by
    by_contra ht
    have := mul_le_mul_of_nonneg_left (show q + 1 ≤ 2 by omega) (show 0 ≤ k by omega)
    linarith
  have hqk : q ≤ k - 1 := by
    by_contra ht
    have := mul_le_mul_of_nonneg_left (show k ≤ q by omega) (show 0 ≤ k by omega)
    linarith
  have h₁ := lower_T n q (show 1 ≤ k + 1 by omega)
  have h₂ := lower_T n (q - 1) (show 1 ≤ k + 1 by omega)
  unfold T at h₁ h₂ eq
  have he : 0 ≤ 1 - k % 2 := by omega
  by_contra hh
  have hz : (q - 1) * (k - q - 1) ≤ 0 := by
    linarith only [H_succ k, h₁, h₂, eq, he, hh]
  have hq' : q = k - 1 := by
    by_contra h
    exact (not_lt_of_ge hz) (mul_pos (by omega) (by omega))
  subst q
  linarith only [H_succ k, h₂, eq, he, hh, hn]

lemma diff_square {n k : ℤ} (hk : 1 ≤ k) (hn : n = k ^ 2) :
    F n (k + 1) - F n k = 1 - k % 2 := by
  rw [exact_T (show 1 ≤ k + 1 by omega) (q := k - 1) (by linarith) (by linarith),
      exact_T hk (q := k - 1) (by linarith) (by linarith)]
  unfold T
  rw [H_succ, hn]
  ring

lemma diff_close {n k : ℤ} (hk : 5 ≤ k)
    (hl : k ^ 2 < n) (hu : n ≤ k ^ 2 + cut k) :
    F n (k + 1) - F n k = k ^ 2 + cut k - n := by
  unfold cut at hu ⊢
  have h : 0 ≤ k % 2 := by omega
  have h' : k ^ 2 + 1 ≤ n := by omega
  rw [exact_T (show 1 ≤ k + 1 by omega) (q := k - 1) (by linarith) (by linarith),
      exact_T (show 1 ≤ k by omega) (q := k) (by linarith) (by linarith)]
  unfold T
  rw [H_succ]
  ring

end Branch

end Signed
