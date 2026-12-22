import Tree.BranchDiff

/-!
# Exact branch rule, including ties
-/
namespace Signed

namespace Branch

lemma sqrt_bounds {n : ℤ} (hn : 29 ≤ n) :
    5 ≤ root n ∧ root n ^ 2 ≤ n ∧ n < (root n + 1) ^ 2 := by
  have he : (n.toNat : ℤ) = n := by omega
  have h₀ : 5 ≤ Nat.sqrt n.toNat := Nat.le_sqrt'.2 (by omega)
  have h₁ : root n ^ 2 ≤ (n.toNat : ℤ) := by
    unfold root
    exact_mod_cast Nat.sqrt_le' n.toNat
  have h₂ : (n.toNat : ℤ) < (root n + 1) ^ 2 := by
    unfold root
    exact_mod_cast Nat.lt_succ_sqrt' n.toNat
  rw [he] at h₁ h₂
  exact ⟨by unfold root; omega, h₁, h₂⟩

lemma size {n : ℤ} (hn : 29 ≤ n) : 4 * (root n + 1) ≤ n - 1 := by
  obtain ⟨hr, h, _⟩ := sqrt_bounds hn
  linarith [mul_nonneg (show 0 ≤ root n - 5 by omega) (show 0 ≤ root n + 1 by omega)]

/-- Strict descent to the square-root index from the left. -/
lemma left {n k : ℤ} (hn : 29 ≤ n) (hk : 1 ≤ k) (hle : k ≤ root n) :
    F n (root n) ≤ F n k ∧ (F n k = F n (root n) → k = root n) := by
  obtain ⟨hr, hlo, _⟩ := sqrt_bounds hn
  induction k, hle using Int.le_induction_down with
  | base => exact ⟨le_rfl, fun _ => rfl⟩
  | pred k hle ih =>
    have step := diff_upper n hk
    have hc : cut (k - 1) ≤ 3 := by unfold cut; omega
    have h : (k - 1) ^ 2 + cut (k - 1) < n := by
      have hp := mul_nonneg (show 0 ≤ root n - k by omega)
        (show 0 ≤ root n + k - 2 by omega)
      linarith
    rw [sub_add_cancel] at step
    have prev := (ih (by omega)).1
    omega

/-- Strict ascent beyond the two possible winners. -/
lemma right {n k : ℤ} (hn : 29 ≤ n) (hkn : 2 * k ≤ n) (hle : root n + 1 ≤ k) :
    F n (root n + 1) ≤ F n k ∧ (F n k = F n (root n + 1) → k = root n + 1) := by
  obtain ⟨hr, _, hhi⟩ := sqrt_bounds hn
  induction k, hle using Int.le_induction with
  | base => exact ⟨le_rfl, fun _ => rfl⟩
  | succ k hle ih =>
    have h : n < k ^ 2 := by
      have hp := mul_nonneg (show 0 ≤ k - (root n + 1) by omega)
        (show 0 ≤ k + (root n + 1) by omega)
      linarith
    have step := diff_below (by omega) hkn h
    have prev := (ih (by omega)).1
    omega

lemma middle {n : ℤ} (hn : 29 ≤ n) :
    M n ≤ F n (root n) ∧ M n ≤ F n (root n + 1) ∧
    (F n (root n) = M n ↔ n - root n ^ 2 ≤ cut (root n)) ∧
    (F n (root n + 1) = M n ↔ cut (root n) ≤ n - root n ^ 2 ∨
      (n = root n ^ 2 ∧ root n % 2 = 1)) := by
  obtain ⟨hr, hlo, _⟩ := sqrt_bounds hn
  have hc : 2 ≤ cut (root n) := by unfold cut; omega
  unfold M pick
  rw [if_neg (show ¬ n < 29 by omega)]
  split
  · rcases eq_or_lt_of_le hlo with h | h
    · have hdiff := diff_square (by omega) h.symm
      omega
    · have hdiff := diff_close hr h (by omega)
      omega
  · have hdiff := diff_upper n (show 1 ≤ root n by omega)
    omega

lemma minimum {n k : ℤ} (hn : 29 ≤ n) (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    M n ≤ F n k ∧ (F n k = M n ↔ Wins n k) := by
  obtain ⟨hl, hr, hl', hr'⟩ := middle hn
  unfold Wins
  rcases le_or_gt k (root n) with h | h
  · obtain ⟨h₁, h₂⟩ := left hn hk h
    exact ⟨le_trans hl h₁, by
      by_cases he : k = root n
      · subst k; omega
      · omega⟩
  · obtain ⟨h₁, h₂⟩ := right hn hkn (by omega)
    exact ⟨le_trans hr h₁, by
      by_cases he : k = root n + 1
      · subst k; omega
      · omega⟩

lemma bounds {n k : ℤ} (hn : 29 ≤ n) (hw : Wins n k) : 6 ≤ k ∧ 4 * k ≤ n - 1 := by
  have h := size hn
  have hr := (sqrt_bounds hn).1
  unfold Wins at hw
  have hc : cut (root n) ≤ 3 := by unfold cut; omega
  by_cases he : root n = 5
  · have : root n ^ 2 = 25 := by rw [he]; norm_num
    omega
  · omega

end Branch

theorem optimal {n k : ℤ} (hn : 29 ≤ n) (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    M n ≤ F n k := (Branch.minimum hn hk hkn).1

theorem wins_iff {n k : ℤ} (hn : 29 ≤ n) :
    Wins n k ↔ 1 ≤ k ∧ 2 * k ≤ n ∧ F n k = M n := by
  constructor
  · intro hw
    obtain ⟨hk, hkn⟩ := Branch.bounds hn hw
    exact ⟨by omega, by omega, (Branch.minimum hn (by omega) (by omega)).2.mpr hw⟩
  · rintro ⟨hk, hkn, he⟩
    exact (Branch.minimum hn hk hkn).2.mp he

theorem wins_large {n k : ℤ} (hn : 29 ≤ n) (hw : Wins n k) : 3 ≤ (n - k - 1) / k := by
  obtain ⟨hk, hkn⟩ := Branch.bounds hn hw
  exact (Int.le_ediv_iff_mul_le (show 0 < k by omega)).2 (by omega)

theorem pick_wins {n : ℤ} (_hn : 29 ≤ n) : Wins n (pick n) := by
  unfold Wins pick
  split <;> omega

end Signed
