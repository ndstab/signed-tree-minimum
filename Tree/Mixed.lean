import Tree.Base

/-!
# Excluding mixed vertices

The local inequality follows from an exact square identity. For the scalar
comparison we use integer witnesses throughout. Write `k = ⌊√n⌋`. For `k ≥ 7`
the candidate with `k+1` branches has just two possible leaf quotients. In
each range for the smaller part size `a` we evaluate the mixed bound at one
suitable integer `p`. The finite computation covers the remaining orders.
-/

namespace Signed

theorem mixed_local {s t x p : ℤ} (h1 : 1 ≤ x) (h2 : 2*x ≤ t-1)
    (ht : t ≤ s) (hp : 4*p ≤ s) :
    2*p*t - p*(p+1) + s - 3*p ≤ t*(t-1)+x*(s+2-3*t+2*x) := by
  have h := mul_nonneg (show 0 ≤ x - 1 by omega)
    (show 0 ≤ 4*s+1-12*p-x by omega)
  linarith only [h, sq_nonneg (2*t-2*p-1-3*x)]

namespace Mixed

private def score (n a p : ℤ) :=
  a*(n-a) + 2*p*(n-a-1) - a*p*(p+1) + (n-a-1) - 3*p

/-- Keeping the witness fixed, it suffices to check a single endpoint
when the two factors below have the same sign. -/
private lemma move (n a c p : ℤ)
    (h : 0 ≤ (a-c)*(n-a-c-(p^2+3*p+1))) :
    score n c p ≤ score n a p := by
  unfold score
  linarith only [h]

private lemma candidate {n k : ℤ} (hk : 7 ≤ k)
    (lo : k^2 ≤ n) (hi : n ≤ k^2 + 2*k) :
    2 * F n (k+1) ≤ -2*k^3-k^2+6*k*n-2*k-6*n+10 ∨
    2 * F n (k+1) ≤ -2*k^3-5*k^2+6*k*n-6*k-2*n+6 := by
  have pos : 0 < k+1 := by omega
  have h₁ : k-2 ≤ (n-(k+1)-1)/(k+1) :=
    (Int.le_ediv_iff_mul_le pos).2 (by linarith)
  have h₂ : (n-(k+1)-1)/(k+1) < k :=
    (Int.ediv_lt_iff_lt_mul pos).2 (by linarith)
  have hq : (n-(k+1)-1)/(k+1) = k-2 ∨ (n-(k+1)-1)/(k+1) = k-1 := by omega
  have hH : 2 * H (k+1) ≤ k^2 := by unfold H; rw [add_sub_cancel_right]; omega
  unfold F E
  rcases hq with hq | hq
  · left
    rw [hq]
    linarith only [hH]
  · right
    rw [hq]
    linarith only [hH]

private lemma large {n k a : ℤ} (hk : 7 ≤ k)
    (lo : k^2 ≤ n) (hi : n ≤ k^2 + 2*k) (ha : 1 ≤ a) (hb : a+2 ≤ n-a) :
    ∃ p : ℤ, 0 ≤ p ∧ 4*p ≤ n-a-1 ∧ F n (k+1) < score n a p := by
  have cand := candidate hk lo hi
  have sq := sq_nonneg (k-7)
  have hp : 4*(k-1) ≤ n-a-1 := by linarith
  by_cases h : a ≤ k
  · refine ⟨k-1, by omega, by omega, lt_of_lt_of_le ?_ (move n a k (k-1) ?_)⟩
    · unfold score
      rcases cand with c | c <;> linarith only [c, lo, hi, sq, hk]
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by linarith)
  by_cases h₁ : a = k+1
  · subst a
    refine ⟨k-2, by omega, by omega, ?_⟩
    unfold score
    rcases cand with c | c <;> linarith only [c, lo, hi, sq, hk]
  by_cases h₂ : a = k+2
  · subst a
    rcases cand with c | c
    · refine ⟨k-3, by omega, by omega, ?_⟩
      unfold score
      linarith only [c, lo, hi, sq, hk]
    · refine ⟨k-2, by omega, by omega, ?_⟩
      unfold score
      linarith only [c, lo, hi, sq, hk]
  by_cases h₃ : a = k+3
  · subst a
    refine ⟨k-3, by omega, by omega, ?_⟩
    unfold score
    rcases cand with c | c <;> linarith only [c, lo, hi, sq, hk]
  by_cases h₄ : a ≤ 2*k+1
  · refine ⟨k-4, by omega, by omega, lt_of_lt_of_le ?_ (move n a (k+4) (k-4) ?_)⟩
    · unfold score
      rcases cand with c | c <;> linarith only [c, lo, hi, sq, hk]
    · exact mul_nonneg (by omega) (by linarith)
  refine ⟨0, by omega, by omega, lt_of_lt_of_le ?_ (move n a (2*k+2) 0 ?_)⟩
  · have aux := mul_nonneg (show 0 ≤ k^2+2*k-n by omega) (show 0 ≤ k-4 by omega)
    unfold score
    rcases cand with c | c <;> linarith only [c, lo, hi, sq, hk, aux]
  · exact mul_nonneg (by omega) (by norm_num; omega)

/-- For small orders evaluate the concave quadratic at a maximizing
integer, truncated to the allowed interval. -/
private def trial (n a : ℤ) := min ((2*(n-a-1)-3)/(2*a)) ((n-a-1)/4)

/-- A direct evaluation of the square root on 29 through 48 keeps the
kernel computation independent of the recursion used by `Nat.sqrt`. -/
private def smallM (n : ℤ) :=
  if n < 29 then P n else
    let r : ℤ := if n < 36 then 5 else 6
    F n (if n-r^2 ≤ cut r then r else r+1)

private lemma smallM_eq {n : ℤ} (hn : n < 49) : smallM n = M n := by
  unfold smallM M pick
  by_cases h : n < 29
  · rw [if_pos h, if_pos h]
  rw [if_neg h, if_neg h]
  have hr : root n = if n < 36 then 5 else 6 := by
    unfold root
    split
    · have h' : 5 = Nat.sqrt n.toNat := Nat.eq_sqrt'.2 ⟨by omega, by omega⟩
      omega
    · have h' : 6 = Nat.sqrt n.toNat := Nat.eq_sqrt'.2 ⟨by omega, by omega⟩
      omega
  rw [hr]

private def check (n a : ℤ) : Bool :=
  decide (1 ≤ a → a+2 ≤ n-a → 4 ≤ n-a →
    0 ≤ trial n a ∧ 4*trial n a ≤ n-a-1 ∧ smallM n < score n a (trial n a))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem small_table : (List.range 49).all (fun n =>
    (List.range 24).all (fun a => check n a)) = true := by decide +kernel

private lemma small {n a : ℤ} (hn : n < 49)
    (ha : 1 ≤ a) (hb : a+2 ≤ n-a) (hb4 : 4 ≤ n-a) :
    ∃ p : ℤ, 0 ≤ p ∧ 4*p ≤ n-a-1 ∧ M n < score n a p := by
  have row := List.all_eq_true.mp small_table n.toNat (List.mem_range.mpr (by omega))
  have cell := List.all_eq_true.mp row a.toNat (List.mem_range.mpr (by omega))
  rw [Int.toNat_of_nonneg (show 0 ≤ n by omega),
      Int.toNat_of_nonneg (show 0 ≤ a by omega)] at cell
  unfold check at cell
  rw [← smallM_eq hn]
  exact ⟨_, of_decide_eq_true cell ha hb hb4⟩

private lemma compare {n a : ℤ}
    (hop : ∀ {m k : ℤ}, 29 ≤ m → 1 ≤ k → 2*k ≤ m → M m ≤ F m k)
    (ha : 1 ≤ a) (hb : a+2 ≤ n-a) (hb4 : 4 ≤ n-a) :
    ∃ p : ℤ, 0 ≤ p ∧ 4*p ≤ n-a-1 ∧ M n < score n a p := by
  by_cases hn : n < 49
  · exact small hn ha hb hb4
  have hs : 7 ≤ n.toNat.sqrt := Nat.le_sqrt.mpr (by omega)
  have hk : 7 ≤ root n := by unfold root; omega
  have lo : root n ^ 2 ≤ n := by
    have e : (n.toNat : ℤ) = n := by omega
    unfold root
    exact (show (n.toNat.sqrt : ℤ) ^ 2 ≤ (n.toNat : ℤ) by
      exact_mod_cast Nat.sqrt_le' n.toNat).trans_eq e
  have hi : n ≤ root n ^ 2 + 2*root n := by
    have e : (n.toNat : ℤ) ≤ root n * root n + root n + root n := by
      unfold root
      exact_mod_cast Nat.sqrt_le_add n.toNat
    linarith only [e, show (n.toNat : ℤ) = n by omega]
  have adm : 2*(root n+1) ≤ n := by linarith only [lo, hk, sq_nonneg (root n-2)]
  obtain ⟨p, hp, hp', hs'⟩ := large hk lo hi ha hb
  exact ⟨p, hp, hp', lt_of_le_of_lt (hop (by omega) (by omega) adm) hs'⟩

end Mixed

theorem mixed_strict_of_optimal
    (hop : ∀ {n k : ℤ}, 29 ≤ n → 1 ≤ k → 2*k ≤ n → M n ≤ F n k)
    {a b : ℤ} (ha : 1 ≤ a) (hb : a+2 ≤ b) (hb4 : 4 ≤ b) :
    ∃ p : ℤ, 0 ≤ p ∧ 4*p ≤ b-1 ∧
      M (a+b) < a*b + 2*p*(b-1) - a*p*(p+1) + (b-1)-3*p := by
  simpa only [Mixed.score, add_sub_cancel_left] using
    Mixed.compare (n := a+b) hop ha (by omega) (by omega)

end Signed
