import Tree.Account

namespace Signed.Tree
open Sum Finset
open scoped Classical
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B]
variable (T : Tree A B) {u v w z : A ⊕ B}

lemma len_zero (h : T.len u v = 0) : u=v := by
  by_contra hn
  obtain ⟨_,⟨_,hw⟩,_⟩ := T.pred u v hn
  omega

lemma tri (u v w : A ⊕ B) : T.len u w ≤ T.len u v + T.len v w := by
  by_cases e : u = v
  · subst u; omega
  obtain ⟨z,hz,_⟩ := T.pred u v e
  have ih := tri z v w
  have := T.step u z w hz.1
  have := hz.2
  omega
termination_by T.len u v
decreasing_by have := hz.2; omega

lemma keep (h : T.Down u v w) (g : T.Down z w u) : T.Down u v z := by
  refine ⟨h.1, ?_⟩
  have ht := T.tri v w z
  rw [T.lsym w z, (T.adj g.1).1] at ht
  have h₁ := h.2
  have h₂ := g.2
  rw [T.lsym z u, T.lsym w u] at h₂
  have := T.step u v z h.1
  omega

lemma snext (i : A) (z : A ⊕ B) (h : inl i ≠ z) :
    ∃ r : B, T.Down (inl i) (inr r) z := by
  obtain ⟨v,hv,_⟩ := T.pred (inl i) z h
  cases v with
  | inl => exact (hv.1 rfl).elim
  | inr y => exact ⟨y,hv⟩

lemma pack_off (i : A) (z : A ⊕ B) (h : inl i ≠ z) (c : ℤ) (hc : c ≠ 0) :
    ∃ U : Finset B, T.num i c - 1 ≤ cnt U ∧
      ∀ y ∈ U, T.Down (inr y) (inl i) z ∧ T.edge i y = c := by
  obtain ⟨r, hr⟩ := T.snext i z h
  refine ⟨(T.pack i c).erase r, cnt_erase _ _, ?_⟩
  intro y hy
  obtain ⟨hne, e⟩ := mem_erase.mp hy
  have he := (mem_filter.mp e).2
  exact ⟨T.extend hr (w:=inr y) (show T.edge i y ≠ 0 by rw [he]; exact hc)
    (fun h => hne (inr.inj h)),he⟩

lemma both_ends {i j : A} {y z : B} (h : T.Down (inr y) (inl i) (inl j))
    (g : T.Down (inr z) (inl j) (inr y)) :
    T.entry i j y z = |T.edge i y + T.val (inl i) (inl j) + T.edge j z| := by
  unfold entry
  rw [if_pos ⟨T.keep h g, g⟩, T.vsym (inr y) (inr z), T.dv g, T.vsym (inl j) (inr y),
    T.dv h]
  simp only [weight]
  congr 1
  ring

lemma same_extra {i j : A} (hne : i ≠ j) (hv : T.val (inl i) (inl j) = 0)
    (c : ℤ) (hc : c = 1 ∨ c = -1) (_hi : 2 ≤ T.num i c) (hj : 2 ≤ T.num j c) :
    2 * (T.num i c - 1) ≤ T.box i j := by
  have hc0 : c ≠ 0 := by omega
  obtain ⟨U,hu,hU⟩ := T.pack_off i (inl j) (by simp [hne]) c hc0
  have g : (∑ _y ∈ U, (2:ℤ)) ≤ ∑ y, ∑ z, T.entry i j y z := by
    refine le_trans (sum_le_sum (s:=U) (g:=fun y => ∑ z, T.entry i j y z) ?_) ?_
    · intro y hy
      obtain ⟨V,hv',hV⟩ := T.pack_off j (inr y) (by simp) c hc0
      obtain ⟨z,hz⟩ := card_pos.mp (show 0 < V.card by unfold cnt at hv'; omega)
      have hd := T.both_ends (hU y hy).1 (hV z hz).1
      rw [(hU y hy).2, (hV z hz).2,hv,abs_eq_max_neg] at hd
      exact le_trans (by show 2 ≤ T.entry i j y z; omega)
        (single_le_sum (fun z _ => T.entry_nn i j y z) (mem_univ z))
    · exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun y _ _ => sum_nonneg fun z _ => T.entry_nn i j y z
  simp only [sum_const,nsmul_eq_mul] at g
  unfold cnt at hu
  unfold box
  omega

end
end Signed.Tree
