import Tree.Local

namespace Signed.Tree
open Sum Finset
open scoped Classical
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B] (T : Tree A B)

/-- A long B path is charged once from each end at most, using ordered pairs.
The first A vertex is fixed in a row, and the last varies. -/
def charge (i : A) (y z : B) : ℤ :=
  ∑ j : A, if i ≠ j then T.entry i j y z else 0

lemma charge_nn (i : A) (y z : B) : 0 ≤ T.charge i y z := by
  refine sum_nonneg fun j _ => ?_
  split
  · exact T.entry_nn i j y z
  · exact le_rfl

lemma charge_at (i : A) (y z : B) (hz : T.edge i z = 0)
    (hd : T.Down (inr y) (inl i) (inr z))
    (hv : 2 ≤ |T.edge i y + T.val (inl i) (inr z)|) :
    2 ≤ T.charge i y z := by
  have hn : y ≠ z := by
    rintro rfl
    exact hd.1 hz
  obtain ⟨j,hj⟩ := T.bb_next (Ne.symm hn)
  have he : i ≠ j := by rintro rfl; exact hj.1 hz
  refine le_trans ?_ (single_le_sum (f:=fun k => if i ≠ k then T.entry i k y z else 0)
    (s:=univ) (fun k _ => ?_) (mem_univ j))
  all_goals dsimp only
  · rw [if_pos he, entry, if_pos ⟨hd,hj⟩, T.dv hd]
    exact hv
  split
  · exact T.entry_nn i k y z
  · exact le_rfl

lemma charge_col (i : A) (z : B) (hz : T.edge i z = 0) :
    2*T.x i ≤ ∑ y, T.charge i y z := by
  by_cases hx : T.x i = 0
  · rw [hx,mul_zero]
    exact sum_nonneg fun y _ => T.charge_nn i y z
  let c : ℤ := if 0 < T.val (inl i) (inr z) then 1 else -1
  have hc : c ≠ 0 := by unfold c; split <;> decide
  obtain ⟨U,hU,g⟩ := T.pack_off i (inr z) (by simp) c hc
  have hcnt : T.x i ≤ cnt U := by
    have h : T.x i ≤ T.num i c - 1 := by
      unfold x at hx ⊢
      unfold c
      split <;> omega
    exact h.trans hU
  have hle : (∑ _y ∈ U, (2:ℤ)) ≤ ∑ y, T.charge i y z := by
    refine le_trans (sum_le_sum (s:=U) (g:=fun y => T.charge i y z) ?_)
      (sum_le_sum_of_subset_of_nonneg (subset_univ U) fun y _ _ => T.charge_nn i y z)
    intro y hy
    refine T.charge_at i y z hz (g y hy).1 ?_
    have h := T.oddAB i z
    rw [abs_eq_max_neg] at h
    rw [(g y hy).2,abs_eq_max_neg]
    unfold c
    split <;> omega
  simp only [sum_const,nsmul_eq_mul] at hle
  unfold cnt at hcnt
  omega

lemma row_bound (i : A) : 2*T.x i*(size B-1-T.t i) ≤ ∑ j, T.off i j := by
  have he : (∑ j, T.off i j) = ∑ z, ∑ y, T.charge i y z := by
    unfold charge
    rw [sum_comm]
    simp_rw [show ∀ y, (∑ z, ∑ j, if i ≠ j then T.entry i j y z else 0) =
      ∑ j, ∑ z, if i ≠ j then T.entry i j y z else 0 from fun y => sum_comm]
    rw [sum_comm (γ := B)]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : i = j <;> simp [h,off,box]
  rw [he]
  have g : (∑ z : B, if T.edge i z ≠ 0 then (0:ℤ) else 2*T.x i) ≤ ∑ z, ∑ y, T.charge i y z := by
    apply sum_le_sum
    intro z _
    split
    · exact sum_nonneg fun y _ => T.charge_nn i y z
    · exact T.charge_col i z (by omega)
  refine le_trans (le_of_eq ?_) g
  have u (z : B) : (if T.edge i z ≠ 0 then (0:ℤ) else 2*T.x i) =
      2*T.x i - (if T.edge i z ≠ 0 then 2*T.x i else 0) := by split <;> ring
  simp_rw [u, sum_sub_distrib, ← sum_filter]
  simp only [sum_const,nsmul_eq_mul,card_univ,t,ns,cnt,size]
  ring

end
end Signed.Tree
