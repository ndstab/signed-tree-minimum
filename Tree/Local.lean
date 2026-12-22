import Tree.Extend

namespace Signed
open Sum Finset
open scoped Classical
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B]
def mono (s : Finset B) (y z : B) : ℤ := if y ∈ s ∧ z ∈ s ∧ y ≠ z then 2 else 0
lemma sum_mono (s : Finset B) : ∑ y, ∑ z, mono s y z = 2 * cnt s * (cnt s - 1) := by
  have g (y : B) : ∑ z, mono s y z = if y ∈ s then 2 * (cnt s - 1) else 0 := by
    by_cases h : y ∈ s
    · have h' (z : B) : mono s y z = (if z ∈ s then (2:ℤ) else 0) -
          (if z = y then 2 else 0) := by
        by_cases e : z = y
        · subst z; simp [mono,h]
        simp [mono,h,Ne.symm e,e]
      simp_rw [h',sum_sub_distrib]
      simp [sum_ite_mem,h,cnt]
      ring
    simp [mono,h]
  simp_rw [g]
  simp [sum_ite_mem,cnt]
  ring

namespace Tree
variable (T : Tree A B)

lemma near (i : A) (y z : B) (hy : T.edge i y ≠ 0) (hz : T.edge i z ≠ 0) (ne : y ≠ z) :
    T.entry i i y z = |T.edge i y + T.edge i z| := by
  have g := T.two (u:=inl i) (v:=inr y) (w:=inr z) hy hz (by simp [ne])
  have g' := T.two (u:=inl i) (v:=inr z) (w:=inr y) hz hy (by simp [Ne.symm ne])
  rw [entry,if_pos ⟨g.1,g'.1⟩,g.2]
  rfl

lemma diag_count (i : A) :
    2 * T.num i 1 * (T.num i 1 - 1) + 2 * T.num i (-1) * (T.num i (-1) - 1) ≤ T.box i i := by
  unfold num box
  rw [← sum_mono,← sum_mono,← sum_add_distrib]
  apply sum_le_sum
  intro y _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro z _
  have g := T.entry_nn i i y z
  simp only [mono, pack, mem_filter, mem_univ, true_and]
  split_ifs with a b b
  · omega
  · rw [T.near i y z (by omega) (by omega) a.2.2,a.1,a.2.1]
    norm_num
  · rw [T.near i y z (by omega) (by omega) b.2.2,b.1,b.2.1]
    norm_num
  · omega

lemma t_pos [Nonempty B] (i : A) : 0 ≤ T.t i := by
  let z : B := Classical.arbitrary B
  obtain ⟨r,h⟩ := T.snext i (inr z) (by simp)
  have := card_pos.mpr (show (T.ns i).Nonempty from ⟨r, mem_filter.mpr ⟨mem_univ _,h.1⟩⟩)
  unfold t cnt
  omega

lemma t_le (i : A) : T.t i ≤ size B - 1 := by
  unfold t cnt size
  have := card_le_univ (T.ns i)
  omega

lemma nx (i : A) : 0 ≤ T.x i := le_max_left _ _

lemma mix_range (i : A) (h : 0 < T.x i) : 2 * T.x i ≤ T.t i - 1 := by
  have := T.counts i
  unfold x at *
  omega

lemma diag_bound [Nonempty B] (i : A) :
    2*(T.t i*(T.t i-1) - 2*T.x i*(T.t i-1-T.x i)) ≤ T.box i i := by
  apply le_trans _ (T.diag_count i)
  have e : T.t i = T.num i 1 + T.num i (-1) - 1 := by have := T.counts i; omega
  rw [e]
  unfold x
  have hp : 0 ≤ T.num i 1 := Int.natCast_nonneg _
  have hn : 0 ≤ T.num i (-1) := Int.natCast_nonneg _
  rcases le_total (T.num i 1) (T.num i (-1)) with g|g
  · rw [min_eq_left g]
    by_cases p : T.num i 1 = 0
    · rw [p, max_eq_left (by omega)]
      have ht := T.t_pos i
      rw [e,p] at ht
      nlinarith
    rw [max_eq_right (by omega)]
    exact le_of_eq (by ring)
  · rw [min_eq_right g]
    by_cases p : T.num i (-1) = 0
    · rw [p, max_eq_left (by omega)]
      have ht := T.t_pos i
      rw [e,p] at ht
      nlinarith
    rw [max_eq_right (by omega)]
    exact le_of_eq (by ring)

lemma maj_count (i : A) (h : T.x i = 0) :
    T.t i ≤ T.num i (T.maj i) ∧ T.num i (-T.maj i) ≤ 1 := by
  have g := T.counts i
  unfold x at h
  unfold maj
  split <;> (try simp only [neg_neg]) <;> omega

lemma minority (i : A) (h : T.x i = 0) (ht : 3 ≤ T.t i)
    (he : T.box i i = 2*(T.t i*(T.t i-1))) : T.num i (-T.maj i) = 1 := by
  have g := T.counts i
  have a := (T.maj_count i h).2
  have d := T.diag_count i
  have hp : 0 ≤ T.num i 1 := Int.natCast_nonneg _
  have hn : 0 ≤ T.num i (-1) := Int.natCast_nonneg _
  by_contra hc
  have h0 : T.num i 1 = 0 ∨ T.num i (-1) = 0 := by
    unfold maj at a hc
    split at a <;> split at hc <;> simp only [neg_neg] at * <;> omega
  rcases h0 with e|e
  · rw [e, show T.num i (-1) = T.t i + 1 by omega] at d
    nlinarith
  · rw [e, show T.num i 1 = T.t i + 1 by omega] at d
    nlinarith

end Tree
end
end Signed
