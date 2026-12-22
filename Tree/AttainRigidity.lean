import Tree.Extend
import Tree.AttainForm

/-!
For any two distinct branches, all edges leaving their connecting path
at one end have the same weight. Thus each shared neighbor is the unique
minority neighbor at both ends. Propagate this equality along the paths.
-/
namespace Signed.Tree
open Sum Finset
open scoped Classical
variable {A B : Type} [Fintype A] [Fintype B] (T : Tree A B)

private lemma zero_extended {i j : A} {y z : B} (hne : i ≠ j) (hz : T.box i j = 0)
    (hy : T.Down (inr y) (inl i) (inl j)) (hw : T.Down (inr z) (inl j) (inl i)) :
    T.edge i y + T.val (inl i) (inl j) + T.edge j z = 0 := by
  have he : T.entry i j y z ≤ T.box i j := by
    exact (single_le_sum (fun w _ => T.entry_nn i j y w) (mem_univ z)).trans
      (single_le_sum (fun v _ => sum_nonneg fun w _ => T.entry_nn i j v w) (mem_univ y))
  obtain ⟨r, hr⟩ := T.snext i (inl j) (by simp [hne])
  have hnr : y ≠ r := by
    intro e
    subst r
    have := hy.2
    have := hr.2
    omega
  have hy' := T.extend (T.keep hr hw) (T.rev hy.1) (by simp [hnr])
  rw [T.both_ends hy (T.keep hw hy'), hz] at he
  exact abs_eq_zero.mp (le_antisymm he (abs_nonneg _))

private lemma off_majority (ht : ∀ i, 3 ≤ T.t i) (hs : ∀ i, T.num i (-T.maj i) = 1)
    {i j : A} (hne : i ≠ j) :
    ∃ y : B, T.Down (inr y) (inl i) (inl j) ∧ T.edge i y = T.maj i := by
  have hc : T.maj i ≠ 0 := by have := T.maj_sign i; omega
  obtain ⟨U,hu,hU⟩ := T.pack_off i (inl j) (by simp [hne]) (T.maj i) hc
  have hm : 3 ≤ T.num i (T.maj i) := by
    have hh := hs i
    have hh' := ht i
    have he := T.counts i
    rcases T.maj_sign i with e|e <;> rw [e] at hh ⊢ <;> simp only [neg_neg] at * <;> omega
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < U.card by unfold cnt at hu; omega)
  exact ⟨y,hU y hy⟩

private lemma minority (hs : ∀ i, T.num i (-T.maj i) = 1) (i : A) :
    ∃! y, T.edge i y = -T.maj i := by
  have hn : (T.pack i (-T.maj i)).card = 1 := by
    have := hs i
    unfold num cnt at this
    omega
  obtain ⟨y, hy⟩ := card_eq_one.mp hn
  have he (z : B) : T.edge i z = -T.maj i ↔ z = y := by
    have h := show z ∈ T.pack i (-T.maj i) ↔ z = y by rw [hy, mem_singleton]
    simpa [pack] using h
  exact ⟨y,(he y).mpr rfl,fun z hz => (he z).mp hz⟩

/-- Only the minority edge at i can start a path from i to another branch.
Otherwise an off-path minority edge and an off-path majority edge give
two extended paths whose sums cannot both vanish. -/
private lemma first_minor (ht : ∀ i, 3 ≤ T.t i) (hs : ∀ i, T.num i (-T.maj i) = 1)
    (hz : ∀ i j, i ≠ j → T.box i j = 0) {i j : A} {r : B} (hne : i ≠ j)
    (hr : T.Down (inl i) (inr r) (inl j)) : T.edge i r = -T.maj i := by
  obtain ⟨y,hy⟩ := (T.minority hs i).exists
  by_contra hf
  have hn : y ≠ r := fun h => hf (h ▸ hy)
  have hc := T.maj_sign i
  have hy' := T.extend hr (w := inr y) (show T.edge i y ≠ 0 by omega) (by simp [hn])
  obtain ⟨w, hw, hw'⟩ := T.off_majority ht hs hne
  obtain ⟨z, he, -⟩ := T.off_majority ht hs hne.symm
  have h₁ := T.zero_extended hne (hz i j hne) hy' he
  have h₂ := T.zero_extended hne (hz i j hne) hw he
  omega

/-- Equality on shared neighbors propagates two edges at a time. -/
private lemma propagate (m : A → B)
    (hm : ∀ (i j : A) (y : B), i ≠ j → T.edge i y ≠ 0 → T.edge j y ≠ 0 → m i = y)
    (i j : A) : m i = m j := by
  by_cases h : i = j
  · rw [h]
  obtain ⟨y,hy⟩ := T.snext i (inl j) (by simp [h])
  obtain ⟨u,hu,-⟩ := T.pred (inr y) (inl j) (by simp)
  cases u with
  | inr z => exact (hu.1 rfl).elim
  | inl l =>
    have hne : i ≠ l := by
      intro e
      subst l
      have := hy.2
      have := hu.2
      omega
    exact (hm i l y hne hy.1 hu.1).trans
      ((hm l i y hne.symm hu.1 hy.1).symm.trans (propagate m hm l j))
termination_by T.len (inl i) (inl j)
decreasing_by have := hy.2; have := hu.2; omega

lemma rigidity [Nonempty A] (ht : ∀ i, 3 ≤ T.t i) (hs : ∀ i, T.num i (-T.maj i) = 1)
    (hm : |∑ i, T.maj i| ≤ 1)
    (hb : ∀ i, T.t i = (size B - 1)/size A ∨ T.t i = (size B - 1)/size A + 1)
    (hz : ∀ i j, i ≠ j → T.box i j = 0) : StarShape T := by
  let m (i : A) := (T.minority hs i).exists.choose
  have hm' (i : A) : T.edge i (m i) = -T.maj i := (T.minority hs i).exists.choose_spec
  have shared (i j : A) (y : B) (hne : i ≠ j) (hi : T.edge i y ≠ 0)
      (hj : T.edge j y ≠ 0) : m i = y := by
    have hd := (T.two (u := inr y) (v := inl i) (w := inl j) hi hj (by simp [hne])).1
    exact (T.minority hs i).unique (hm' i) (T.first_minor ht hs hz hne hd)
  let a := Classical.arbitrary A
  let o := m a
  have hmo (i : A) : m i = o := T.propagate m shared i a
  have ho (i : A) : T.edge i o = -T.maj i := by rw [← hmo i, hm']
  refine ⟨o, ?_, ?_, ?_, ?_, hb⟩
  · intro i
    have := T.maj_sign i
    rw [ho]
    omega
  · intro y hy
    obtain ⟨i,hi⟩ := T.bb_next hy
    refine ⟨i, hi.1, ?_⟩
    intro j hj
    by_contra he
    exact hy ((shared j i y he hj hi.1).symm.trans (hmo j))
  · intro i y hy hiy
    have hn : T.edge i y ≠ -T.maj i := fun e => hy ((T.minority hs i).unique e (ho i))
    have := T.unit i y hiy
    have := T.maj_sign i
    rw [ho]
    omega
  · simp_rw [ho, sum_neg_distrib, abs_neg]
    exact hm

end Signed.Tree
