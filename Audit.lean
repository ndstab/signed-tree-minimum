import Tree

/-!
Independent type checks for the public theorems, a quotient/remainder
restatement of the numerical answer, and adversarial boundary tests.
This file is not imported by the proof.
-/
open Signed SimpleGraph
namespace Audit

-- Formula in quotient/remainder form, retaining the odd/even cutoff.
def published (n : ℤ) : ℤ :=
  if n ≤ 28 then n*n/4 else
  let r : ℤ := Nat.sqrt n.toNat
  let c : ℤ := if r % 2 = 0 then 3 else 2
  let k := if n - r^2 ≤ c then r else r+1
  let q := (n-1-k)/k
  let u := (n-1-k)%k
  k*(n-k) + k*q*(q-1) + 2*q*u + (k-1)^2/2

theorem formula (n : ℤ) : published n = M n := by
  by_cases hn : n ≤ 28
  · rw [published, if_pos hn, M, if_pos (by omega)]
    rfl
  have hc : (if root n % 2 = 0 then (3:ℤ) else 2) = cut (root n) := by
    unfold cut; split <;> omega
  rw [published, if_neg hn, M, if_neg (by omega)]
  change (let c : ℤ := if root n % 2 = 0 then 3 else 2
          let k := if n - root n ^ 2 ≤ c then root n else root n+1
          let q := (n-1-k)/k
          let u := (n-1-k)%k
          k*(n-k) + k*q*(q-1) + 2*q*u + (k-1)^2/2) = _
  rw [hc]
  let k := pick n
  let q := (n-1-k)/k
  let u := (n-1-k)%k
  change k*(n-k) + k*q*(q-1) + 2*q*u + (k-1)^2/2 = F n k
  unfold F E H
  rw [show n-k-1 = n-1-k by ring]
  change k*(n-k) + k*q*(q-1) + 2*q*u + (k-1)^2/2 =
    k*(n-k)+(2*q*(n-1-k)-k*q*(q+1))+(k-1)^2/2
  have hu : u + k*q = n-1-k := Int.emod_add_mul_ediv _ _
  linarith only [congrArg (fun z => 2*q*z) hu]

-- The quantified target, without the GraphRealized abbreviation.
example (n : ℤ) (hn : 2 ≤ n) :
    IsLeast { m : ℤ | ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (w : V → V → ℤ)
      (h : G.IsTree) (hw : IsSigning G w), (Fintype.card V : ℤ) = n ∧ wiener h hw = m }
      (published n) := by
  rw [formula]
  exact exact_minimum hn

example {V : Type} [Fintype V] {G : SimpleGraph V} {w : V → V → ℤ}
    (h : G.IsTree) (hw : IsSigning G w) (hn : 2 ≤ Fintype.card V) :
    published (Fintype.card V) ≤ wiener h hw ∧
    (wiener h hw = published (Fintype.card V) ↔ ∃ k, HasShape w k) := by
  rw [formula]
  exact ⟨lower_bound h hw hn, equality_iff h hw hn⟩

-- The path ties at 29 and misses at 30. A strict improvement on 222 is impossible.
example : M 29 = 210 ∧ M 29 = P 29 := ⟨Branch.base29.2,M29⟩
example : M 30 = 222 ∧ M 30 < P 30 := ⟨Branch.M30,Branch.base30⟩
example : ¬GraphRealized 30 221 := by
  intro h
  have : M 30 ≤ 221 := (exact_minimum (n:=30) (by decide)).2 h
  rw [Branch.M30] at this
  omega

-- Five branches lose on 31 despite being close to sqrt(31).
example : M 31 = 234 ∧ F 31 5 = 238 := by
  have hr : root 31 = 5 := by
    change (Nat.sqrt 31 : ℤ) = 5
    rw [show Nat.sqrt 31 = 5 from (Nat.eq_sqrt'.2 (by decide)).symm]
    rfl
  unfold M pick
  rw [hr]
  decide +kernel

-- Dropping the odd-square exception or always taking the same cutoff fails.
example (k : ℤ) : Code 39 k ↔ k = 6 ∨ k = 7 := by
  have hr : root 39 = 6 := by
    change (Nat.sqrt 39 : ℤ) = 6
    rw [show Nat.sqrt 39 = 6 from (Nat.eq_sqrt'.2 (by decide)).symm]
    rfl
  unfold Code Wins; rw [hr]; norm_num [cut]
example (k : ℤ) : Code 49 k ↔ k = 7 ∨ k = 8 := by
  have hr : root 49 = 7 := by
    change (Nat.sqrt 49 : ℤ) = 7
    rw [show Nat.sqrt 49 = 7 from (Nat.eq_sqrt'.2 (by decide)).symm]
    rfl
  unfold Code Wins; rw [hr]; norm_num [cut]
example (k : ℤ) : Code 50 k ↔ k = 7 := by
  have hr : root 50 = 7 := by
    change (Nat.sqrt 50 : ℤ) = 7
    rw [show Nat.sqrt 50 = 7 from (Nat.eq_sqrt'.2 (by decide)).symm]
    rfl
  unfold Code Wins; rw [hr]; norm_num [cut]
example : F 39 6 = 350 ∧ F 39 7 = 350 ∧ F 49 7 = 512 ∧ F 49 8 = 512 ∧
    F 50 7 < F 50 8 ∧ F 51 7 = F 51 8 := by decide +kernel

end Audit

#check Signed.exact_minimum
#check Signed.equality_iff
#check Signed.HasShape.code
#check Signed.attain_code
#check Signed.iso_iff_code
#check Signed.infinitely_many_ties
#check Signed.asymptotic_error
#print axioms Signed.exact_minimum
#print axioms Signed.lower_bound
#print axioms Signed.equality_iff
#print axioms Signed.attain_code
#print axioms Signed.iso_iff_code
#print axioms Signed.infinitely_many_ties
#print axioms Signed.asymptotic_error
#print axioms Signed.Branch.sharp_growth
#print axioms Audit.formula

/- Additional statement checks for the unsigned problem. -/
namespace Audit
open Orden
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V}

-- No matrix or private distance model in this check. The endpoint distance
-- is the least absolute edge sum over simple paths, as in Spiro's definition.
omit [Fintype V] in
theorem spiro_distance (h : G.IsTree) (σ : G.edgeSet → Bool) (x y : V) :
    IsLeast {d : ℤ | ∃ p : G.Walk x y, p.IsPath ∧ |(p.edges.map (Orden.sign σ)).sum| = d}
      (distance h σ s(x,y)) := by
  obtain ⟨p,hp⟩ := (h.existsUnique_path x y).exists
  refine ⟨⟨p,hp,(on_any_path h σ p hp).symm⟩, ?_⟩
  rintro _ ⟨q,hq,rfl⟩
  exact (on_any_path h σ q hq).le

example (h : G.IsTree) :
    IsLeast {d : ℤ | ∃ σ : G.edgeSet → Bool,
      (∑ e : Sym2 V with ¬ e.IsDiag, distance h σ e) = d} (Wstar h) :=
  Wstar_spec h

theorem nested_minimum (n : ℤ) (hn : 2 ≤ n) :
    IsLeast {d : ℤ | ∃ (X : Type) (_ : Fintype X) (T : SimpleGraph X) (t : T.IsTree),
      (Fintype.card X : ℤ) = n ∧ Wstar t = d} (published n) := by
  rw [formula]
  exact Orden.minimum hn

-- On 31 vertices the classification gives six branches, each with four leaves.
theorem order31 (h : G.IsTree) (hn : Fintype.card V = 31) :
    Wstar h = 234 ↔ ∃ (A : Type) (_ : Fintype A) (t : A → ℕ)
      (e : (A ⊕ Option (Σ i, Fin (t i))) ≃ V),
      Fintype.card A = 6 ∧ (∀ i, t i = 4) ∧ (∀ x y, G.Adj (e x) (e y) ↔ linked t x y) := by
  have hc : size V = 31 := by simp [size, hn]
  have hr : root 31 = 5 := by
    change (Nat.sqrt 31 : ℤ) = 5
    rw [show Nat.sqrt 31 = 5 from (Nat.eq_sqrt'.2 (by decide)).symm]
    rfl
  have hm : M (size V) = 234 := by
    rw [hc]; unfold M pick; rw [hr]; decide +kernel
  have hk (k : ℤ) : permitted (size V) k ↔ k = 6 := by
    rw [hc, permitted_iff]; unfold Wins; rw [hr]; norm_num [cut]
  rw [← hm, attains_iff h (by omega)]
  constructor
  · rintro ⟨A,FA,t,e,hk',hs,ht,he⟩
    have ha : (Fintype.card A : ℤ) = 6 := (hk _).mp hk'
    refine ⟨A,FA,t,e,by omega,?_,he⟩
    change (∑ i, (t i : ℤ)) = size V - Fintype.card A - 1 at hs
    rw [hc,ha] at hs
    have hol (i : A) : (4:ℤ) ≤ t i := by
      specialize ht i
      rw [show (Fintype.card V : ℤ) = 31 from hc, ha] at ht
      omega
    have heq : (∑ _ : A, (4:ℤ)) = ∑ i, (t i : ℤ) := by
      rw [hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ha]
      norm_num
    intro i
    have hv := (Finset.sum_eq_sum_iff_of_le (fun j _ => hol j)).mp heq i (Finset.mem_univ _)
    omega
  · rintro ⟨A,FA,t,e,ha,ht,he⟩
    refine ⟨A,FA,t,e,(hk _).mpr (by omega),?_,?_,he⟩
    · norm_num [ht,ha,hn]
    · intro i; norm_num [ht,ha,hn]
end Audit

#check Orden.question2
#check Orden.minimum
#check Orden.Wstar_spec
#check Audit.spiro_distance
#check Audit.nested_minimum
#check Audit.order31
#print Orden.Signing
#print Orden.sign
#print Orden.total
#print Orden.distance
#print Orden.Listed
#print Orden.linked
#print Orden.permitted
#print Orden.W
#print Orden.Wstar
#print axioms Orden.Wstar_spec
#print axioms Orden.minimum
#print axioms Orden.question2
#print axioms Audit.spiro_distance
#print axioms Audit.nested_minimum
#print axioms Audit.order31
