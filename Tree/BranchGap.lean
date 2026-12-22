import Tree.Branch

/-!
# Sharp two-step growth

Starting at order 28, the winning score's improvement over the path increases
by at least three every two vertices. The first step is the only one with
equality, even without an upper bound on the order.
-/
namespace Signed
namespace Branch

private lemma gap_F {n k : ℤ} (hn : 31 ≤ n) (hk : 6 ≤ k) (hkn : 4 * k ≤ n - 1) :
    F (n + 2) k + 4 ≤ F n k + (n + 1) := by
  have hp : 1 ≤ k := by omega
  obtain ⟨q, lo, _, eq⟩ := active_T (n + 2) hp
  have h := lower_T n q hp
  have gap : 2 * k + 4 * (q - 1) + 4 ≤ n + 1 := by
    by_cases hq : q ≤ 4
    · omega
    by_cases hq' : q = 5
    · subst q; omega
    · have h₁ := mul_le_mul_of_nonneg_right (show 2 ≤ k - 4 by omega)
        (show 0 ≤ q - 2 by omega)
      linarith [show 6 ≤ q by omega]
  unfold T at h eq
  linarith only [h, eq, gap]

lemma M30 : M 30 = 222 := by
  have hr : root 30 = 5 := by
    have h : (5 : ℕ) = Nat.sqrt 30 := Nat.eq_sqrt'.2 (by decide)
    change (Nat.sqrt 30 : ℤ) = 5
    rw [← h]
    rfl
  unfold M pick
  rw [hr]
  decide +kernel

private lemma gap_four {n : ℤ} (hn : 29 ≤ n) : M (n + 2) + 4 ≤ M n + (n + 1) := by
  by_cases hb : n = 29 ∨ n = 30
  · rcases hb with rfl | rfl
    · rw [base29.2]
      have h : M (29 + 2) ≤ F (29 + 2) 6 := optimal (by decide) (by decide) (by decide)
      exact le_trans (add_le_add_right h 4) (by decide +kernel)
    · rw [M30]
      have h : M (30 + 2) ≤ F (30 + 2) 6 := optimal (by decide) (by decide) (by decide)
      exact le_trans (add_le_add_right h 4) (by decide +kernel)
  obtain ⟨hk, hkn⟩ := bounds hn (pick_wins hn)
  have ho : M (n + 2) ≤ F (n + 2) (pick n) := optimal (by omega) (by omega) (by omega)
  have he : M n = F n (pick n) := if_neg (by omega)
  rw [he]
  exact le_trans (add_le_add_right ho 4) (gap_F (by omega) hk hkn)

/-- The two-step gain is at least three, with equality only on the step 28 to 30. -/
theorem sharp_growth {n : ℤ} (hn : 28 ≤ n) :
    3 ≤ (P (n + 2) - M (n + 2)) - (P n - M n) ∧
    ((P (n + 2) - M (n + 2)) - (P n - M n) = 3 ↔ n = 28) := by
  rcases eq_or_lt_of_le hn with h | h
  · subst n
    rw [show (28 : ℤ) + 2 = 30 by decide, M30]
    decide +kernel
  · rw [path_step]
    have := gap_four (show 29 ≤ n by omega)
    omega

end Branch
end Signed
