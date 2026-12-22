import Tree.Local
import Tree.Balance
import Tree.Branch

/-!
# Discarding entries of size at most one

Each discarded vertex accounts for at most one unit of the total degree
excess. Balance the remaining entries and apply the padded comparison.
Equality forces every vertex to remain.
-/

namespace Signed.Tree
open Finset
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] (T : Tree A B)

/-- Vertices on the smaller side of degree at least three. -/
def large : Finset A := univ.filter fun i => 2 ≤ T.t i

lemma large_sum [Nonempty B] :
    size B - 1 - (size A - cnt T.large) ≤ ∑ i ∈ T.large, T.t i := by
  have bound : (∑ i ∈ univ \ T.large, T.t i) ≤ ∑ _i ∈ univ \ T.large, (1 : ℤ) := by
    refine sum_le_sum ?_
    intro i hi
    have := (mem_sdiff.mp hi).2
    simp only [large, mem_filter, mem_univ, true_and] at this
    omega
  rw [sum_sdiff_eq_sub (subset_univ T.large), T.t_sum, sum_const, nsmul_eq_mul, mul_one,
    card_sdiff_of_subset (subset_univ T.large), card_univ] at bound
  unfold size cnt at *
  have := card_le_univ T.large
  omega

lemma large_pos [Nonempty B] (hb : size A + 2 ≤ size B) : 1 ≤ cnt T.large := by
  have h := T.large_sum
  by_contra ht
  have he : T.large = ∅ := card_eq_zero.mp (by unfold cnt at ht; omega)
  rw [he, sum_empty] at h
  simp only [cnt, card_empty, Nat.cast_zero] at h
  omega

lemma large_cost [Nonempty B] (hb : size A + 2 ≤ size B) :
    M (size A + size B) ≤ size A * size B + (∑ i, T.t i * (T.t i - 1)) + H (cnt T.large) ∧
    (size A * size B + (∑ i, T.t i * (T.t i - 1)) + H (cnt T.large) = M (size A + size B) →
      29 ≤ size A + size B ∧ Wins (size A + size B) (size A) ∧ T.large = univ ∧
      (∀ i, 3 ≤ T.t i) ∧
      (∀ i, T.t i = (size B - 1) / size A ∨ T.t i = (size B - 1) / size A + 1)) := by
  let l := size A - cnt T.large
  have hk := T.large_pos hb
  have hl : 0 ≤ l := by
    have := card_le_univ T.large
    unfold l size cnt
    omega
  have hsum : size B - 1 - l ≤ ∑ i ∈ T.large, T.t i := T.large_sum
  obtain ⟨hbal, heq⟩ := balance T.large T.t hk (by omega) hsum
  have hall : (∑ i ∈ T.large, T.t i * (T.t i - 1)) ≤ ∑ i, T.t i * (T.t i - 1) := by
    refine sum_le_sum_of_subset_of_nonneg (subset_univ T.large) ?_
    intro i _ _
    simpa using integer_support 0 (T.t i)
  have pad := padded (n := size A + size B) hk hl (by omega)
  have hf : F (size A + size B - 2 * l) (cnt T.large) + l * (size A + size B - l) =
      size A * size B + E (cnt T.large) (size B - 1 - l) + H (cnt T.large) := by
    unfold F
    rw [show size A + size B - 2 * l - cnt T.large - 1 = size B - 1 - l by omega]
    unfold l
    ring
  rw [hf] at pad
  obtain ⟨hp, hp'⟩ := pad
  refine ⟨by omega, ?_⟩
  intro he
  obtain ⟨hl0, hn, hw⟩ := hp' (by omega)
  have hk' : cnt T.large = size A := by omega
  have hu : T.large = univ := eq_univ_of_card _ (by unfold size cnt at hk'; omega)
  rw [hk'] at hw
  have hb' := heq (by omega)
  rw [hl0, sub_zero, hk', hu] at hb'
  have hq := wins_large hn hw
  rw [show size A + size B - size A - 1 = size B - 1 by ring] at hq
  exact ⟨hn, hw, hu, fun i => by have := hb' i (mem_univ i); omega,
    fun i => hb' i (mem_univ i)⟩

end
end Signed.Tree
