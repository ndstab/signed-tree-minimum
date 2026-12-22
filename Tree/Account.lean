import Tree.Routes

namespace Signed
open Sum Finset
open scoped Classical
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B]

lemma exchange {I J Y Z : Type} [Fintype I] [Fintype J] [Fintype Y] [Fintype Z]
    (f : I → J → Y → Z → ℤ) :
    (∑ i, ∑ j, ∑ y, ∑ z, f i j y z) = ∑ y, ∑ z, ∑ i, ∑ j, f i j y z := by
  simp_rw [show ∀ i, (∑ j, ∑ y, ∑ z, f i j y z) = ∑ y, ∑ z, ∑ j, f i j y z from
    fun i => by rw [sum_comm]; exact sum_congr rfl fun y _ => sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_comm

lemma sum_eq_one {X : Type} [Fintype X] (p : X → Prop) [DecidablePred p]
    (h : ∃! x, p x) : (∑ x : X, if p x then (1:ℤ) else 0) = 1 := by
  obtain ⟨x,hx,hu⟩ := h
  rw [sum_eq_single x, if_pos hx]
  · exact fun y _ hy => if_neg (fun h => hy (hu y h))
  · simp

lemma subbox {X Y : Type} [Fintype X] [Fintype Y] (s : Finset X) (t : Finset Y)
    (f : X → Y → ℤ) (hf : ∀ x y, 0 ≤ f x y)
    (h : ∀ x ∈ s, ∀ y ∈ t, 2 ≤ f x y) :
    2 * cnt s * cnt t ≤ ∑ x, ∑ y, f x y := by
  have g : (∑ _x ∈ s, ∑ _y ∈ t, (2:ℤ)) ≤ ∑ x, ∑ y, f x y := by
    refine le_trans (sum_le_sum (s:=s) (fun x hx =>
      le_trans (sum_le_sum (s:=t) (h x hx))
        (sum_le_sum_of_subset_of_nonneg (subset_univ t) (fun y _ _ => hf x y)))) ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ s)
      fun x _ _ => sum_nonneg fun y _ => hf x y
  simp only [sum_const, nsmul_eq_mul] at g
  unfold cnt
  linarith

omit [Fintype A] in
lemma cnt_erase (s : Finset A) (a : A) : cnt s - 1 ≤ cnt (s.erase a) := by
  by_cases h : a ∈ s
  · unfold cnt; rw [card_erase_of_mem h]; omega
  · rw [erase_eq_of_notMem h]; omega

namespace Tree
variable (T : Tree A B)
def ns (i : A) : Finset B := univ.filter (fun y => T.edge i y ≠ 0)
def t (i : A) : ℤ := cnt (T.ns i) - 1
def pack (i : A) (c : ℤ) : Finset B := univ.filter (fun y => T.edge i y = c)
def num (i : A) (c : ℤ) : ℤ := cnt (T.pack i c)
def maj (i : A) : ℤ := if T.num i 1 ≥ T.num i (-1) then 1 else -1
def x (i : A) : ℤ := max 0 (min (T.num i 1) (T.num i (-1)) - 1)

lemma counts (i : A) : T.num i 1 + T.num i (-1) = T.t i + 1 := by
  suffices T.num i 1 + T.num i (-1) = cnt (T.ns i) by unfold t; omega
  simp only [num, pack, ns, cnt, ← sum_boole, ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  by_cases h : T.edge i y = 0
  · simp [h]
  rcases T.unit i y h with g|g <;> simp [g]

lemma maj_sign (i : A) : T.maj i = 1 ∨ T.maj i = -1 := by unfold maj; split <;> simp

lemma t_sum [Nonempty B] : ∑ i, T.t i = size B - 1 := by
  let z : A ⊕ B := inr (Classical.arbitrary B)
  let f (u v : A ⊕ B) : ℤ := if T.Down u v z then 1 else 0
  have hf (u : A ⊕ B) : ∑ v, f u v = if u = z then 0 else 1 := by
    by_cases h : u = z
    · subst u
      have hh (v : A ⊕ B) : ¬T.Down z v z := fun hv => by
        have := hv.2
        have := (T.diag z).1
        omega
      simp [f,hh]
    rw [if_neg h]
    exact sum_eq_one _ (T.pred u z h)
  have he (i : A) (y : B) : f (inl i) (inr y) + f (inr y) (inl i) =
      if T.edge i y ≠ 0 then 1 else 0 := by
    unfold f Down
    simp only [weight]
    by_cases h : T.edge i y = 0
    · simp [h]
    have h' := T.step (inl i) (inr y) z h
    split_ifs <;> omega
  have htotal : (∑ u, ∑ v, f u v) = size A + size B - 1 := by
    simp_rw [hf, show ∀ u, (if u = z then (0:ℤ) else 1) =
      1 - (if u = z then 1 else 0) by intro u; split <;> rfl]
    simp [sum_sub_distrib, Fintype.card_sum, size]
  rw [Fintype.sum_sum_type] at htotal
  simp only [Fintype.sum_sum_type, show ∀ i j, f (inl i) (inl j) = 0 by
    simp [f,Down,weight],show ∀ i j, f (inr i) (inr j) = 0 by
    simp [f,Down,weight],sum_const_zero, zero_add,add_zero] at htotal
  rw [sum_comm (γ := B), ← sum_add_distrib] at htotal
  simp_rw [← sum_add_distrib, he, sum_boole] at htotal
  simp only [t, ns, cnt, sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one]
  unfold size at htotal ⊢
  omega

/-- Each ordered B-pair is routed through its unique two endpoint neighbors. -/
def entry (i j : A) (y z : B) : ℤ :=
  if T.Down (inr y) (inl i) (inr z) ∧ T.Down (inr z) (inl j) (inr y)
  then |T.val (inr y) (inr z)| else 0

def box (i j : A) : ℤ := ∑ y, ∑ z, T.entry i j y z
def off (i j : A) : ℤ := if i ≠ j then T.box i j else 0

lemma entry_nn (i j : A) (y z : B) : 0 ≤ T.entry i j y z := by
  unfold entry; split
  · exact abs_nonneg _
  · exact le_rfl

lemma box_nn (i j : A) : 0 ≤ T.box i j :=
  sum_nonneg fun y _ => sum_nonneg fun z _ => T.entry_nn i j y z

lemma off_nn (i j : A) : 0 ≤ T.off i j := by
  unfold off; split
  · exact T.box_nn i j
  · exact le_rfl

lemma bb_next {y z : B} (h : y ≠ z) : ∃ i : A, T.Down (inr y) (inl i) (inr z) := by
  obtain ⟨v,hv,_⟩ := T.pred (inr y) (inr z) (by simp [h])
  cases v with
  | inl i => exact ⟨i,hv⟩
  | inr => exact (hv.1 rfl).elim

lemma bb_sum : (∑ y : B, ∑ z : B, |T.val (inr y) (inr z)|) =
    (∑ i, T.box i i) + ∑ i, ∑ j, T.off i j := by
  have h (y z : B) : ∑ i, ∑ j, T.entry i j y z = |T.val (inr y) (inr z)| := by
    by_cases he : y = z
    · subst z; simp [entry,(T.diag (inr y)).2]
    obtain ⟨i,hi⟩ := T.bb_next he
    obtain ⟨j,hj⟩ := T.bb_next (Ne.symm he)
    rw [sum_eq_single i, sum_eq_single j, entry, if_pos ⟨hi,hj⟩]
    · intro k _ hkj
      exact if_neg fun a => hkj (inl.inj (T.down_unique a.2 hj))
    · simp
    · intro k _ hki
      exact sum_eq_zero fun j _ => if_neg fun a => hki (inl.inj (T.down_unique a.1 hi))
    · simp
  simp_rw [← h]
  rw [← exchange T.entry, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have g (j : A) : (∑ y, ∑ z, T.entry i j y z) =
      (if i = j then T.box i i else 0) + T.off i j := by
    by_cases he : i = j <;> simp [he,off,box]
  simp_rw [g, sum_add_distrib]
  simp

end Tree
end
end Signed
