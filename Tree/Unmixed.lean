import Tree.Large

/-! No mixed vertices. Pairs of the same majority sign must contribute at
least two, either directly or after extending both ends. In the equality
case there are enough extensions that every indirect payment is strict. -/

namespace Signed.Tree
open Sum Finset
open scoped Classical
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B] (T : Tree A B)

/-- Combined contribution indexed by the two A endpoints. -/
def pay (i j : A) := |T.val (inl i) (inl j)| + T.off i j

def like (i j : A) : ℤ := if i ≠ j ∧ T.maj i = T.maj j then 1 else 0

lemma pay_nn (i j : A) : 0 ≤ T.pay i j := add_nonneg (abs_nonneg _) (T.off_nn i j)

lemma pay_same (hx : ∀ i, T.x i = 0) {i j : A} (hi : 2 ≤ T.t i) (hj : 2 ≤ T.t j) :
    2 * T.like i j ≤ T.pay i j ∧
    (3 ≤ T.t i → 2 * T.like i j = T.pay i j → i ≠ j → T.box i j = 0) := by
  by_cases ne : i = j
  · subst j
    simp [like, pay,off,(T.diag (inl i)).2]
  have nn := T.box_nn i j
  have ha := abs_nonneg (T.val (inl i) (inl j))
  unfold pay like off
  rw [if_pos ne]
  by_cases h : T.maj i = T.maj j
  · rw [if_pos ⟨ne,h⟩]
    by_cases hz : T.val (inl i) (inl j) = 0
    · have gi := (T.maj_count i (hx i)).1
      have gj := (T.maj_count j (hx j)).1
      rw [← h] at gj
      have := T.same_extra ne hz (T.maj i) (T.maj_sign i) (by omega) (by omega)
      omega
    · have := T.evenAA i j hz
      omega
  · rw [if_neg (fun e => h e.2)]
    omega

lemma major_sum (hx : ∀ i, T.x i = 0) :
    2*H (cnt T.large) ≤ ∑ i, ∑ j, T.pay i j ∧
    ((∑ i, ∑ j, T.pay i j) = 2*H (cnt T.large) →
      T.large = univ → (∀ i, 3 ≤ T.t i) →
      |∑ i, T.maj i| ≤ 1 ∧ ∀ i j, i ≠ j → T.box i j = 0) := by
  have lo (i : A) (hi : i ∈ T.large) (j : A) (hj : j ∈ T.large) :
      2 * T.like i j ≤ T.pay i j :=
    (T.pay_same hx (mem_filter.mp hi).2 (mem_filter.mp hj).2).1
  have hl := sum_le_sum (s:=T.large) (fun i hi => sum_le_sum (lo i hi))
  have hs : (∑ i ∈ T.large, ∑ j ∈ T.large, T.pay i j) ≤ ∑ i, ∑ j, T.pay i j := by
    refine le_trans (sum_le_sum (s:=T.large) (g:=fun i => ∑ j, T.pay i j)
      (fun i _ => sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => T.pay_nn i j))) ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun i _ _ => sum_nonneg fun j _ => T.pay_nn i j
  have hm := mono_pairs T.large T.maj (fun i _ => T.maj_sign i)
  change H (cnt T.large) ≤ (∑ i ∈ T.large, ∑ j ∈ T.large, T.like i j) ∧
    ((∑ i ∈ T.large, ∑ j ∈ T.large, T.like i j) = H (cnt T.large) →
      |∑ i ∈ T.large, T.maj i| ≤ 1) at hm
  have hd := hl
  simp_rw [← mul_sum] at hd
  refine ⟨by omega, ?_⟩
  intro he hlarge ht
  have hmaj := hm.2 (by omega)
  rw [hlarge] at hmaj
  refine ⟨hmaj, ?_⟩
  have heq : (∑ i ∈ T.large, ∑ j ∈ T.large, 2*T.like i j) =
       ∑ i ∈ T.large, ∑ j ∈ T.large, T.pay i j := by
    simp_rw [← mul_sum]
    omega
  intro i j ne
  have hi : i ∈ T.large := by rw [hlarge]; simp
  have hj : j ∈ T.large := by rw [hlarge]; simp
  have hr := (sum_eq_sum_iff_of_le (fun i hi => sum_le_sum (lo i hi))).mp heq i hi
  have hij := (sum_eq_sum_iff_of_le (lo i hi)).mp hr j hj
  exact (T.pay_same hx (show 2 ≤ T.t i by have := ht i; omega)
    (show 2 ≤ T.t j by have := ht j; omega)).2 (ht i) hij ne

lemma plain_bound [Nonempty B] (hb : size A + 2 ≤ size B) (hx : ∀ i, T.x i = 0) :
    2*M (size A + size B) ≤ score2 T ∧
    (score2 T = 2*M (size A + size B) →
      29 ≤ size A + size B ∧ Wins (size A + size B) (size A) ∧
      (∀ i, 3 ≤ T.t i) ∧ (∀ i, T.num i (-T.maj i) = 1) ∧
      |∑ i, T.maj i| ≤ 1 ∧
      (∀ i, T.t i = (size B - 1)/size A ∨ T.t i = (size B - 1)/size A + 1) ∧
      (∀ i j, i ≠ j → T.box i j = 0)) := by
  have hc := T.large_cost hb
  have hm := T.major_sum hx
  have hd (i : A) (_ : i ∈ univ) : 2*(T.t i*(T.t i-1)) ≤ T.box i i := by
    simpa only [hx, mul_zero,zero_mul,sub_zero] using T.diag_bound i
  have ho := sum_le_sum hd
  rw [← mul_sum] at ho
  have he : score2 T = 2 * (∑ i : A, ∑ y : B, |T.val (inl i) (inr y)|) +
        (∑ i, T.box i i) + (∑ i, ∑ j, T.pay i j) := by
    rw [score2, T.bb_sum]
    simp only [pay, sum_add_distrib]
    ring
  have := T.ab_bound
  have h1 := hc.1
  have h2 := hm.1
  refine ⟨by omega, ?_⟩
  intro h
  obtain ⟨hn,hw,hl,ht,hb'⟩ := hc.2 (by omega)
  obtain ⟨hs,hz⟩ := hm.2 (by omega) hl ht
  refine ⟨hn,hw,ht,?_,hs,hb',hz⟩
  have heq : (∑ i, 2*(T.t i*(T.t i-1))) = ∑ i, T.box i i := by
    rw [← mul_sum]; omega
  intro i
  exact T.minority i (hx i) (ht i) ((sum_eq_sum_iff_of_le hd).mp heq i (mem_univ i)).symm

end
end Signed.Tree
