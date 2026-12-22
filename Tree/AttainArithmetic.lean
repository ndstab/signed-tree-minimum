import Tree.Base

/-! Arithmetic used in the explicit constructions. -/
namespace Signed

theorem path_product {a b : ℤ} (hab : a ≤ b) (hba : b ≤ a + 1) :
    a * b = P (a + b) := by
  unfold P
  have h : b = a ∨ b = a + 1 := by omega
  rcases h with h | h <;> subst b
  · have he : (a + a) * (a + a) = 4 * (a * a) := by ring
    omega
  · have he : (a + (a + 1)) * (a + (a + 1)) = 4 * (a * (a + 1)) + 1 := by ring
    omega

namespace TwoLevel
open Finset
variable {A : Type} [Fintype A]

/-- Every branch has either the quotient number of leaves or one more. -/
def BalancedLeaves (t : A → ℕ) (s : ℤ) : Prop :=
  (∑ i, (t i : ℤ)) = s ∧
  ∀ i, (t i : ℤ) = s / Fintype.card A ∨ (t i : ℤ) = s / Fintype.card A + 1

/-- Each central edge has weight ±1, and the two counts differ by at most one. -/
def BalancedSigns (c : A → ℤ) : Prop :=
  (∀ i, c i = 1 ∨ c i = -1) ∧ |∑ i, c i| ≤ 1

private theorem select (A : Type) [Fintype A] (r : ℤ) (hr : 0 ≤ r)
    (hra : r ≤ Fintype.card A) :
    ∃ b : A → ℤ, (∀ i, b i = 0 ∨ b i = 1) ∧ ∑ i, b i = r := by
  classical
  have h : r.toNat ≤ (univ : Finset A).card := by rw [card_univ]; omega
  obtain ⟨u, -, hu⟩ := Finset.exists_subset_card_eq h
  refine ⟨fun i => if i ∈ u then 1 else 0, fun i => ?_, ?_⟩
  · dsimp only; split <;> simp
  · rw [sum_boole, filter_mem_eq_inter, univ_inter, hu]
    omega

theorem exists_signs (A : Type) [Fintype A] : ∃ c : A → ℤ, BalancedSigns c := by
  obtain ⟨b, hb, hs⟩ := select A ((Fintype.card A : ℤ) / 2) (by omega) (by omega)
  refine ⟨fun i => 2 * b i - 1, fun i => ?_, ?_⟩
  · specialize hb i
    dsimp only
    omega
  · rw [sum_sub_distrib, ← mul_sum, hs, sum_const, card_univ, nsmul_eq_mul, mul_one]
    rw [abs_le]
    omega

theorem exists_leaves (A : Type) [Fintype A] [Nonempty A] {s : ℤ} (hs : 0 ≤ s) :
    ∃ t : A → ℕ, BalancedLeaves t s := by
  let k := (Fintype.card A : ℤ)
  have hk : 0 < k := by unfold k; exact_mod_cast Fintype.card_pos
  have hq := Int.ediv_nonneg hs hk.le
  obtain ⟨b, hb, hr⟩ := select A (s % k) (Int.emod_nonneg s hk.ne')
    (Int.emod_lt_of_pos s hk).le
  have ht (i : A) : (((s / k + b i).toNat : ℕ) : ℤ) = s / k + b i := by
    specialize hb i
    omega
  refine ⟨fun i => (s / k + b i).toNat, ?_, ?_⟩
  · simp_rw [ht]
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hr, add_comm]
    exact Int.emod_add_mul_ediv s k
  · intro i
    rw [ht]
    specialize hb i
    unfold k
    omega

theorem leaf_polynomial {s : ℤ} {t : A → ℕ} (ht : BalancedLeaves t s) :
    ∑ i, (t i : ℤ) * ((t i : ℤ) - 1) = E (Fintype.card A) s := by
  let q := s / (Fintype.card A : ℤ)
  have eq (i : A) : (t i : ℤ) * ((t i : ℤ) - 1) = 2 * q * (t i : ℤ) - q * (q + 1) := by
    rcases ht.2 i with h | h <;> rw [h] <;> unfold q <;> ring
  simp_rw [eq]
  rw [sum_sub_distrib, ← mul_sum, ht.1, sum_const, card_univ, nsmul_eq_mul]
  unfold E q
  ring

private theorem sign_parity {c : A → ℤ} (hc : BalancedSigns c) :
    (∑ i, c i) ^ 2 = (Fintype.card A : ℤ) % 2 := by
  have he (i : A) : c i = 2 * (if c i = 1 then 1 else 0) - 1 := by
    rcases hc.1 i with h | h <;> norm_num [h]
  have hs : (∑ i, c i) = 2 * (∑ i, if c i = 1 then (1 : ℤ) else 0) - Fintype.card A := by
    conv => lhs; arg 2; ext i; rw [he i]
    rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, mul_one]
  have ha := abs_le.mp hc.2
  have hc' : (∑ i, c i) = -1 ∨ (∑ i, c i) = 0 ∨ (∑ i, c i) = 1 := by omega
  rcases hc' with h | h | h <;> rw [h] <;> norm_num <;> omega

theorem sign_polynomial {c : A → ℤ} (hc : BalancedSigns c) :
    (Fintype.card A : ℤ) ^ 2 + (∑ i, c i) ^ 2 - 2 * Fintype.card A =
      2 * H (Fintype.card A) := by
  rw [sign_parity hc]
  let k := (Fintype.card A : ℤ)
  change k ^ 2 + k % 2 - 2 * k = 2 * ((k - 1) ^ 2 / 2)
  have h : k = 2 * (k / 2) ∨ k = 2 * (k / 2) + 1 := by omega
  rcases h with h | h
  · have h' : (k - 1) ^ 2 = 2 * (2 * (k / 2) ^ 2 - 2 * (k / 2)) + 1 := by
      conv => lhs; rw [h]
      ring
    have e : (k - 1) ^ 2 = k ^ 2 - 2 * k + 1 := by ring
    omega
  · have h' : (k - 1) ^ 2 = 4 * (k / 2) ^ 2 := by
      conv => lhs; rw [h]
      ring
    have e : (k - 1) ^ 2 = k ^ 2 - 2 * k + 1 := by ring
    omega

end TwoLevel
end Signed
