import Tree.BranchRule

/-!
# Comparing with a path and ruling out padding

The growth estimate here works for every winning order starting at 29.
The only finite checks are the strict inequalities below 29 and the two
base values at orders 29 and 30.
-/

namespace Signed

namespace Branch

set_option maxHeartbeats 1000000 in
private theorem small_table : ∀ i : Fin 29, ∀ j : Fin 14,
    1 ≤ (j.val : ℤ) → 2 * (j.val : ℤ) + 2 ≤ i.val → P i.val < F i.val j.val := by
  decide +kernel

theorem small {n k : ℤ} (hn : n < 29) (hk : 1 ≤ k) (hkn : 2 * k + 2 ≤ n) :
    P n < F n k := by
  have h := small_table ⟨n.toNat, by omega⟩ ⟨k.toNat, by omega⟩
  simp only [Int.toNat_of_nonneg (show 0 ≤ n by omega),
    Int.toNat_of_nonneg (show 0 ≤ k by omega)] at h
  exact h hk hkn

lemma base29 : M 29 = P 29 ∧ M 29 = 210 := by
  have hr : root 29 = 5 := by
    have h : (5 : ℕ) = Nat.sqrt 29 := Nat.eq_sqrt'.2 (by decide)
    change (Nat.sqrt 29 : ℤ) = 5
    rw [← h]
    rfl
  unfold M pick
  rw [hr]
  decide +kernel

lemma base30 : M 30 < P 30 := by
  exact lt_of_le_of_lt (optimal (k := 6) (by decide) (by decide) (by decide)) (by decide +kernel)

lemma path_step (n : ℤ) : P (n + 2) = P n + (n + 1) := by
  unfold P
  rw [show (n + 2) * (n + 2) = n * n + 4 * (n + 1) by ring,
    Int.add_mul_ediv_left _ _ (by decide : (4 : ℤ) ≠ 0)]

/-- Use the affine piece active at the larger order as a lower bound at the
smaller order. For q at least five, the strict gap follows from
`(k - 4) * (q - 2) > 4`. -/
lemma growth_F {n k : ℤ} (hk : 6 ≤ k) (hkn : 4 * k ≤ n - 1) :
    F (n + 2) k < F n k + (n + 1) := by
  have hp : 1 ≤ k := by omega
  obtain ⟨q, lo, _, eq⟩ := active_T (n + 2) hp
  have h := lower_T n q hp
  have gap : 2 * k + 4 * (q - 1) < n + 1 := by
    by_cases hq : q ≤ 4
    · omega
    · have h₁ := mul_le_mul_of_nonneg_right (show 2 ≤ k - 4 by omega)
        (show 0 ≤ q - 2 by omega)
      linarith
  unfold T at h eq
  linarith only [h, eq, gap]

lemma growth {n : ℤ} (hn : 28 ≤ n) : M (n + 2) < M n + (n + 1) := by
  rcases eq_or_lt_of_le hn with he | h
  · subst n
    have h₀ : M 28 = P 28 := by decide +kernel
    rw [h₀, ← path_step]
    exact base30
  have hn' : 29 ≤ n := by omega
  obtain ⟨hk, hkn⟩ := bounds hn' (pick_wins hn')
  have ho : M (n + 2) ≤ F (n + 2) (pick n) := optimal (by omega) (by omega) (by omega)
  have he : M n = F n (pick n) := if_neg (by omega)
  exact lt_of_le_of_lt ho (by rw [he]; exact growth_F hk hkn)

lemma step_all (n : ℤ) :
    M (n + 2) ≤ M n + (n + 1) ∧ (M (n + 2) = M n + (n + 1) → n < 28) := by
  by_cases hn : 28 ≤ n
  · have := growth hn
    omega
  · unfold M
    rw [if_pos (show n < 29 by omega)]
    by_cases h : n + 2 < 29
    · rw [if_pos h, path_step]
      omega
    · have : n + 2 = 29 := by omega
      have h₁ := path_step n
      have h₂ := base29.1
      unfold M at h₂
      rw [this] at h₁ ⊢
      omega

lemma path_weak {n : ℤ} (hn : 28 ≤ n) : M n ≤ P n ∧ M (n + 1) ≤ P (n + 1) := by
  induction n, hn using Int.le_induction with
  | base => exact ⟨le_of_eq (by decide +kernel), le_of_eq base29.1⟩
  | succ n hn ih =>
    refine ⟨ih.2, ?_⟩
    rw [show n + 1 + 1 = n + 2 by ring, path_step]
    have := growth hn
    omega

end Branch

theorem path_compare {n : ℤ} (_hn : 2 ≤ n) : M n ≤ P n ∧ (P n = M n ↔ n ≤ 29) := by
  rcases lt_trichotomy n 29 with h | h | h
  · unfold M
    rw [if_pos h]
    omega
  · subst n
    have := Branch.base29.1
    omega
  · have hn' : 28 ≤ n - 2 := by omega
    have h₁ := (Branch.path_weak hn').1
    have h₂ := Branch.growth hn'
    have h₃ := Branch.path_step (n - 2)
    rw [sub_add_cancel] at h₂ h₃
    omega

theorem M29 : M 29 = P 29 := ((path_compare (n := 29) (by decide)).2.mpr (by decide)).symm

/-- Adding pairs of vertices at path cost cannot create new minimizers. -/
theorem padded {n k l : ℤ} (hk : 1 ≤ k) (hl : 0 ≤ l) (hn : 2 * k + 2 ≤ n - 2 * l) :
    M n ≤ F (n - 2 * l) k + l * (n - l) ∧
    (F (n - 2 * l) k + l * (n - l) = M n → l = 0 ∧ 29 ≤ n ∧ Wins n k) := by
  induction l, hl using Int.le_induction generalizing n with
  | base =>
    simp only [mul_zero, sub_zero, zero_mul, add_zero, true_and] at hn ⊢
    by_cases h : n < 29
    · have h₀ := Branch.small h hk hn
      have h₁ : M n = P n := if_pos h
      omega
    · have h' : 29 ≤ n := by omega
      exact ⟨optimal h' hk (by omega), fun he => ⟨h', (wins_iff h').mpr ⟨hk, by omega, he⟩⟩⟩
  | succ l hl ih =>
    obtain ⟨h₁, h₂⟩ := ih (n := n - 2) (by omega)
    obtain ⟨h₃, h₄⟩ := Branch.step_all (n - 2)
    rw [sub_add_cancel] at h₃ h₄
    rw [show n - 2 * (l + 1) = n - 2 - 2 * l by ring,
        show (l + 1) * (n - (l + 1)) = l * (n - 2 - l) + (n - 2 + 1) by ring]
    have hlt : M n < F (n - 2 - 2 * l) k + (l * (n - 2 - l) + (n - 2 + 1)) := by
      by_contra ht
      have he := h₂ (by omega)
      have := h₄ (by omega)
      omega
    exact ⟨hlt.le, fun he => (ne_of_lt hlt he.symm).elim⟩

end Signed
