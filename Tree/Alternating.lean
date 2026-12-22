import Tree.Account
import Tree.Branch
import Tree.AttainArithmetic

/-!
# The balanced bipartition

In the equality case the same-part costs all vanish. The two edges to
any two different neighbors of one vertex must then cancel. Conversely,
successive pairs of edges cancel on every route in an alternating tree.
-/
namespace Signed
open Sum Finset
open scoped Classical

variable {A B : Type} [Fintype A] [Fintype B]

def Alternating (T : Tree A B) : Prop :=
  ∀ u v w : A ⊕ B, v ≠ w → weight T.edge u v ≠ 0 → weight T.edge u w ≠ 0 →
    weight T.edge u v = - weight T.edge u w

namespace Alternating
variable {T : Tree A B}

lemma size_bound [Nonempty B] (h : Alternating T) : size B ≤ size A+1 := by
  have hn (i : A) (c : ℤ) (hc : c ≠ 0) : T.num i c ≤ 1 := by
    have hc' : (T.pack i c).card ≤ 1 := by
      apply card_le_one.mpr
      intro y hy z hz
      have hy' := (mem_filter.mp hy).2
      have hz' := (mem_filter.mp hz).2
      by_contra he
      have hw : T.edge i y = -T.edge i z :=
        h (inl i) (inr y) (inr z) (by simp [he]) (hy'.trans_ne hc) (hz'.trans_ne hc)
      omega
    unfold Tree.num cnt
    omega
  have ht (i : A) : T.t i ≤ 1 := by
    have h₁ := hn i 1 (by decide)
    have h₂ := hn i (-1) (by decide)
    have h₃ := T.counts i
    omega
  have hs := sum_le_card_nsmul univ T.t (1:ℤ) (fun i _ => ht i)
  rw [T.t_sum, card_univ, nsmul_eq_mul, mul_one] at hs
  unfold size at *
  omega

lemma cost_le_one (h : Alternating T) (u z : A ⊕ B) : |T.val u z| ≤ 1 := by
  by_cases e : u = z
  · subst z; simp [(T.diag u).2]
  obtain ⟨v, hv, -⟩ := T.pred u z e
  by_cases e' : v = z
  · subst v
    rw [(T.adj hv.1).2]
    cases u with
    | inl i =>
      cases z with
      | inl => exact (hv.1 rfl).elim
      | inr y => rcases T.unit i y hv.1 with h' | h' <;> norm_num [weight, h', abs_le]
    | inr y =>
      cases z with
      | inr => exact (hv.1 rfl).elim
      | inl i => rcases T.unit i y hv.1 with h' | h' <;> norm_num [weight, h', abs_le]
  obtain ⟨w, hw, -⟩ := T.pred v z e'
  have ne : u ≠ w := by
    intro he
    subst w
    have := hv.2
    have := hw.2
    omega
  have hw' := h v u w ne (T.rev hv.1) hw.1
  rw [T.dv hv, T.dv hw, T.ws u v, hw', neg_add_cancel_left]
  exact cost_le_one h w z
termination_by T.len u z
decreasing_by have := hv.2; have := hw.2; omega

lemma score (h : Alternating T) : score2 T = 2 * (size A * size B) := by
  have aa (i j : A) : |T.val (inl i) (inl j)| = 0 := by
    have p := T.parity (inl i) (inl j)
    simp only [Sum.elim_inl] at p
    have q := h.cost_le_one (inl i) (inl j)
    rw [abs_eq_max_neg] at q ⊢
    omega
  have bb (y z : B) : |T.val (inr y) (inr z)| = 0 := by
    have p := T.parity (inr y) (inr z)
    simp only [Sum.elim_inr] at p
    have q := h.cost_le_one (inr y) (inr z)
    rw [abs_eq_max_neg] at q ⊢
    omega
  have ab (i : A) (y : B) : |T.val (inl i) (inr y)| = 1 :=
    le_antisymm (h.cost_le_one _ _) (T.oddAB i y)
  simp [score2, aa, bb, ab, size]

end Alternating

private lemma vanish {X : Type} [Fintype X] (f : X → X → ℤ)
    (h : (∑ i, ∑ j, |f i j|) = 0) (i j : X) : f i j = 0 := by
  have hr := (sum_eq_zero_iff_of_nonneg
    (fun x _ => sum_nonneg (fun y _ => abs_nonneg (f x y)))).mp h i (mem_univ i)
  exact abs_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    (fun y _ => abs_nonneg (f i y))).mp hr j (mem_univ j))

theorem balanced (T : Tree A B) (ha : 1 ≤ size A) (hab : size A ≤ size B)
    (hb : size B ≤ size A+1) :
    2*M (size A + size B) ≤ score2 T ∧
    (score2 T = 2*M (size A + size B) ↔ size A + size B ≤ 29 ∧ Alternating T) := by
  obtain ⟨hl, he⟩ := path_compare (show 2 ≤ size A + size B by omega)
  rw [← path_product hab hb] at hl he
  have hn₁ : 0 ≤ ∑ i : A, ∑ j : A, |T.val (inl i) (inl j)| :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => abs_nonneg _
  have hn₂ : 0 ≤ ∑ y : B, ∑ z : B, |T.val (inr y) (inr z)| :=
    sum_nonneg fun y _ => sum_nonneg fun z _ => abs_nonneg _
  have hn₃ := T.ab_bound
  refine ⟨by unfold score2; omega, ?_⟩
  constructor
  · intro h
    unfold score2 at h
    refine ⟨he.mp (by omega), ?_⟩
    have aa := vanish (fun i j => T.val (inl i) (inl j)) (by dsimp only; omega)
    have bb := vanish (fun y z => T.val (inr y) (inr z)) (by dsimp only; omega)
    intro u v w ne hv hw
    have hs := (T.two hv hw ne).2
    have zero : T.val v w = 0 := by
      cases u <;> cases v <;> cases w <;> first
      | exact (hv rfl).elim
      | exact (hw rfl).elim
      | exact aa _ _
      | exact bb _ _
    omega
  · rintro ⟨hn, h⟩
    rw [h.score, he.mpr hn]

end Signed
