import Tree.AttainShape
import Tree.AttainPath

/-! Computing the score of every balanced two-level construction. -/
namespace Signed
open Sum Finset
namespace TwoLevel
variable {A : Type} [Fintype A] [DecidableEq A] {t : A → ℕ} {c : A → ℤ}

private theorem aa (t : A → ℕ) (hc : BalancedSigns c) :
    (∑ i : A, ∑ j : A, |val (t := t) c (inl i) (inl j)|) =
      2 * H (Fintype.card A) := by
  have he (i j : A) : |val (t := t) c (inl i) (inl j)| =
      1 + c i * c j - (if i = j then 2 else 0) := by
    by_cases h : i = j
    · subst j
      rcases hc.1 i with hi|hi <;> norm_num [val, hi]
    · rcases hc.1 i with hi|hi <;> rcases hc.1 j with hj|hj <;>
        norm_num [val, h, hi, hj]
  rw [← sign_polynomial hc]
  simp_rw [he, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  simp [← sum_mul]
  ring

private theorem ab (t : A → ℕ) (hc : BalancedSigns c) :
    (∑ i : A, ∑ y : Other t, |val c (inl i) (inr y)|) =
      (Fintype.card A : ℤ) * Fintype.card (Other t) := by
  have he (i : A) (y : Other t) : |val c (inl i) (inr y)| = 1 := by
    cases y <;> rcases hc.1 i with h|h <;> simp [val, h] <;> split <;> simp
  simp_rw [he]
  simp

private theorem leaf_row (hc : BalancedSigns c) (p : Leaf t) :
    (∑ q : Leaf t, |val c (inr (some p)) (inr (some q))|) = 2 * ((t p.1 : ℤ) - 1) := by
  have he (q : Leaf t) : |val c (inr (some p)) (inr (some q))| =
      (if p.1 = q.1 then 2 else 0) - (if p = q then 2 else 0) := by
    by_cases h : p = q
    · subst q; simp [val]
    · by_cases hi : p.1 = q.1
      · rcases hc.1 p.1 with h'|h' <;> norm_num [val, h, h', ← hi]
      · simp [val, h, hi]
  simp_rw [he, sum_sub_distrib]
  rw [Fintype.sum_sigma]
  have hr (i : A) : (∑ _ : Fin (t i), if p.1 = i then (2 : ℤ) else 0) =
      if p.1 = i then (t i : ℤ) * 2 else 0 := by
    by_cases h : p.1 = i <;> simp [h]
  simp_rw [hr]
  simp
  ring

private theorem bb {s : ℤ} (hc : BalancedSigns c) (ht : BalancedLeaves t s) :
    (∑ y : Other t, ∑ z : Other t, |val c (inr y) (inr z)|) =
      2 * E (Fintype.card A) s := by
  have hn (q : Other t) : |val c (inr none) (inr q)| = 0 := by simp [val]
  have hz (q : Leaf t) : |val c (inr (some q)) (inr none)| = 0 := by simp [val]
  simp only [Fintype.sum_option, hn, hz, sum_const_zero, zero_add]
  rw [← leaf_polynomial ht, mul_sum, Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  simp_rw [leaf_row hc]
  simp
  ring

omit [DecidableEq A] in
theorem card_other {s : ℤ} (ht : BalancedLeaves t s) :
    (Fintype.card (Other t) : ℤ) = s + 1 := by
  simp [Other, Leaf, Nat.cast_sum, ht.1]

/-- Every assignment of the central signs and leaf counts satisfying the balance
conditions attains the candidate score. No correlation between them is needed. -/
theorem score {s : ℤ} (hc : BalancedSigns c) (ht : BalancedLeaves t s) :
    score2 (tree t c hc.1) = 2 * F ((Fintype.card A : ℤ) + (s + 1)) (Fintype.card A) := by
  simp only [score2, tree]
  rw [aa t hc, ab t hc, bb hc ht, card_other ht]
  unfold F
  rw [add_sub_cancel_left, add_sub_cancel_right]
  ring

end TwoLevel

/-- An explicit witness for every admissible number of branches. -/
theorem attain_star (n k : ℤ) (hk : 1 ≤ k) (hn : 2 * k ≤ n) : Realized n (F n k) := by
  let A := Fin k.toNat
  have ha : (Fintype.card A : ℤ) = k := by unfold A; rw [Fintype.card_fin]; omega
  haveI : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨t, ht⟩ := TwoLevel.exists_leaves A (show 0 ≤ n - k - 1 by omega)
  obtain ⟨c, hc⟩ := TwoLevel.exists_signs A
  have hb := TwoLevel.card_other ht
  refine ⟨A, TwoLevel.Other t, inferInstance, inferInstance, TwoLevel.tree t c hc.1,
    by omega, by omega, by omega, ?_⟩
  rw [TwoLevel.score hc ht, ha, show k + (n - k - 1 + 1) = n by omega]
end Signed
