import Tree.Local
import Tree.Balance
import Tree.Branch
import Tree.Mixed

/-!
# Summing the mixed bounds

One selected mixed vertex supplies the extra term. Every other row,
including each other mixed row, covers the same linear supporting bound.
-/
namespace Signed.Tree
open Sum Finset
open scoped Classical
variable {A B : Type} [Fintype A] [Fintype B]

lemma exclude_mixed (T : Tree A B) [Nonempty B] (ha : 1 ≤ size A)
    (hb : size A+2 ≤ size B) (hm : ∃ i, 0 < T.x i)
    (hrow : ∀ i, 2*T.x i*(size B-1-T.t i) ≤ ∑ j, T.off i j) :
    2*M (size A + size B) < score2 T := by
  obtain ⟨r, hr⟩ := hm
  have hb4 : 4 ≤ size B := by
    have := T.mix_range r hr
    have := T.t_le r
    omega
  obtain ⟨p,hp,hp',hstrict⟩ := mixed_strict_of_optimal optimal ha hb hb4
  have point (i : A) :
      2 * (2*p*T.t i - p*(p+1) + (if i = r then size B-1-3*p else 0)) ≤
        T.box i i + ∑ j, T.off i j := by
    have hd := T.diag_bound i
    have ho := hrow i
    by_cases h : 0 < T.x i
    · have hloc := mixed_local (show 1 ≤ T.x i by omega) (T.mix_range i h) (T.t_le i) hp'
      split <;> linarith only [hd, ho, hloc, hp', hp]
    · have hne : i ≠ r := by intro e; subst i; contradiction
      have hz : T.x i = 0 := by have := T.nx i; omega
      rw [if_neg hne]
      rw [hz] at hd ho
      linarith only [hd, ho, integer_support p (T.t i)]
  have hs := sum_le_sum (s := univ) (fun i _ => point i)
  rw [← mul_sum, sum_add_distrib, sum_sub_distrib, ← mul_sum, T.t_sum,
      sum_const, card_univ, nsmul_eq_mul, sum_ite_eq', if_pos (mem_univ r),
      sum_add_distrib, ← T.bb_sum] at hs
  have hn : 0 ≤ ∑ i : A, ∑ j : A, |T.val (inl i) (inl j)| :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  unfold score2
  have hab := T.ab_bound
  unfold size at hab hstrict hs ⊢
  linarith only [hn, hs, hab, hstrict]

end Signed.Tree
