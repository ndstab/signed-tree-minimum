import Tree.BranchRule
import Mathlib.Data.Real.Sqrt

/-!
# An explicit error bound for the asymptotic formula

Multiplication by the branch count clears the denominator in the balancing
cost. Its rounding error and the parity error together have elementary
integer bounds. The remaining estimate uses only `|k - √n| ≤ 1`.
-/
namespace Signed

private lemma E_round (s : ℤ) {k : ℤ} (hk : 0 < k) :
    0 ≤ 4*k*E k s - 4*s*(s-k) ∧ 4*k*E k s - 4*s*(s-k) ≤ k^2 := by
  have lo : s/k*k ≤ s := (Int.le_ediv_iff_mul_le hk).mp le_rfl
  have hi : s < (s/k+1)*k := (Int.ediv_lt_iff_lt_mul hk).mp (by omega)
  have e := mul_nonneg (show 0 ≤ s - s/k*k by omega)
    (show 0 ≤ k-(s - s/k*k) by linarith)
  unfold E
  constructor
  · linarith only [e]
  · linarith only [sq_nonneg (k-2*(s - s/k*k))]

private lemma F_round (n : ℤ) {k : ℤ} (hk : 0 < k) :
    let d := 4*k*F n k - (4*k^2*n-2*k^3+4*k^2-12*k*n+12*k+4*(n-1)^2)
    0 ≤ d ∧ d ≤ k^2+2*k := by
  obtain ⟨hl, hu⟩ := E_round (n-k-1) hk
  have hlo : k*((k-1)^2-1) ≤ k*(2*H k) :=
    mul_le_mul_of_nonneg_left (by unfold H; omega) hk.le
  have hhi : k*(2*H k) ≤ k*(k-1)^2 :=
    mul_le_mul_of_nonneg_left (by unfold H; omega) hk.le
  dsimp only [F]
  constructor <;> linarith only [hl, hu, hlo, hhi]

private lemma F_error {x k w : ℝ} (hk : 5 ≤ k) (hx : 5 ≤ x)
    (hlo : x-1 ≤ k) (hhi : k ≤ x+1)
    (h : let d := 4*k*w - (4*k^2*x^2-2*k^3+4*k^2-12*k*x^2+12*k+4*(x^2-1)^2)
         0 ≤ d ∧ d ≤ k^2+2*k) :
    |w - (2*x^3 - 7/2*x^2)| ≤ 2*x := by
  obtain ⟨hl, hu⟩ := h
  have pos : 0 < 4*k := by linarith
  rw [abs_le]
  constructor
  · have m := mul_nonneg (show 0 ≤ x+1-k by linarith)
      (show 0 ≤ k*(k+x) by positivity)
    have t := mul_nonneg (show 0 ≤ k+1-x by linarith)
      (show 0 ≤ 2*k+8*x by positivity)
    apply (mul_le_mul_iff_right₀ pos).mp
    linarith only [hl, m, t, sq_nonneg (x*(k-x)), hk, hlo]
  · have m := mul_nonneg (show 0 ≤ k+1-x by linarith)
      (mul_nonneg (show 0 ≤ k by linarith) (show 0 ≤ k+x-4 by linarith))
    have t := mul_nonneg (show 0 ≤ x+1-k by linarith)
      (show 0 ≤ k+1-x by linarith)
    have u := mul_nonneg (sq_nonneg x) t
    apply (mul_le_mul_iff_right₀ pos).mp
    linarith only [hu, m, u, sq_nonneg (k-x), sq_nonneg (x-5), hx, hhi]

/-- A uniform explicit form of the asymptotic expansion, valid from order 29. -/
theorem asymptotic_error {n : ℤ} (hn : 29 ≤ n) :
    |(M n : ℝ) - (2*(Real.sqrt n)^3 - 7/2*(n : ℝ))| ≤ 2*Real.sqrt n := by
  obtain ⟨hr, hl, hu⟩ := Branch.sqrt_bounds hn
  have hr' : (5 : ℝ) ≤ root n := by exact_mod_cast hr
  have hl' : (root n : ℝ) ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by exact_mod_cast hl)
  have hu' : Real.sqrt n ≤ (root n : ℝ)+1 :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by exact_mod_cast hu.le⟩
  have hp : root n ≤ pick n ∧ pick n ≤ root n + 1 := by
    unfold pick
    split <;> omega
  have hp' : (root n : ℝ) ≤ pick n ∧ (pick n : ℝ) ≤ root n + 1 := by exact_mod_cast hp
  have hn' : 0 ≤ (n : ℝ) := by exact_mod_cast (show 0 ≤ n by omega)
  have hs := Real.sq_sqrt hn'
  unfold M
  rw [if_neg (by omega : ¬ n < 29)]
  have he := F_error (x := Real.sqrt n) (k := pick n) (w := F n (pick n))
    (by linarith) (by linarith) (by linarith) (by linarith) (by
      dsimp only
      rw [hs]
      exact_mod_cast F_round n (show 0 < pick n by omega))
  rwa [hs] at he

end Signed
