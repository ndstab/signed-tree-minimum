import Tree.Branch

/-!
# Unbounded orders with two winning branch counts
-/
namespace Signed

/-- The two branch counts tie exactly at the stated cutoff and at odd squares. -/
theorem branch_tie_iff (n : ℤ) :
    (Wins n (root n) ∧ Wins n (root n + 1)) ↔
      n - root n ^ 2 = cut (root n) ∨ (n = root n ^ 2 ∧ root n % 2 = 1) := by
  unfold Wins cut
  omega

/-- Every square starting at 36 gives a tie two or three vertices later. -/
theorem cutoff_tie {r : ℤ} (hr : 6 ≤ r) :
    30 ≤ r ^ 2 + cut r ∧ root (r ^ 2 + cut r) = r ∧
    Wins (r ^ 2 + cut r) r ∧ Wins (r ^ 2 + cut r) (r + 1) := by
  have hc : 2 ≤ cut r ∧ cut r ≤ 3 := by unfold cut; omega
  have hn : 30 ≤ r ^ 2 + cut r := by
    linarith [sq_nonneg (r - 6), hc.1]
  have he : root (r ^ 2 + cut r) = r := by
    obtain ⟨hl, hlo, hhi⟩ := Branch.sqrt_bounds (show 29 ≤ r ^ 2 + cut r by omega)
    let t := root (r ^ 2 + cut r)
    rcases lt_trichotomy t r with h | h | h
    · have hp := mul_nonneg (show 0 ≤ r - (t + 1) by omega) (show 0 ≤ r + (t + 1) by omega)
      unfold t at hp
      linarith [hc.1]
    · exact h
    · have hp := mul_nonneg (show 0 ≤ t - (r + 1) by omega) (show 0 ≤ t + (r + 1) by omega)
      unfold t at hp
      linarith [hc.2]
  refine ⟨hn, he, ?_⟩
  unfold Wins
  rw [he]
  omega

/-- Above every bound are orders with two distinct winning branch counts. -/
theorem arbitrarily_large_ties (b : ℤ) :
    ∃ n r : ℤ, b < n ∧ 30 ≤ n ∧ Wins n r ∧ Wins n (r + 1) := by
  let r := max b 6
  have hr : 6 ≤ r := le_max_right _ _
  have hb : b ≤ r := le_max_left _ _
  obtain ⟨hn, _, hw⟩ := cutoff_tie hr
  refine ⟨r ^ 2 + cut r, r, ?_, hn, hw⟩
  have hc : 2 ≤ cut r := by unfold cut; omega
  linarith [sq_nonneg (r - 1)]

end Signed
