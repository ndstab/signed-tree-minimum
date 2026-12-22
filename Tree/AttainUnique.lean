import Tree.AttainIso

/-!
For fixed order, balanced two-level trees are determined up to unsigned
isomorphism by their branch count. Any isomorphism of connected trees
also preserves the pair of bipartition sizes up to exchange.
-/
namespace Signed
open Sum Finset
open scoped Classical
variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
variable {T : Tree A B} {U : Tree C D}

namespace UnsignedIso

private def color {X Y : Type} : X ⊕ Y → ℤ := Sum.elim (fun _ => 1) (fun _ => -1)

private theorem opp {X Y : Type} {E : X → Y → ℤ} {u v : X ⊕ Y} (h : weight E u v ≠ 0) :
    color u = -color v := by
  rcases u with i|y <;> rcases v with j|z <;> simp [color, weight] at *

private theorem same_sign (e : (A ⊕ B) ≃ (C ⊕ D))
    (he : ∀ u v, weight T.edge u v ≠ 0 ↔ weight U.edge (e u) (e v) ≠ 0) (u z : A ⊕ B) :
    color u = color (e u) ↔ color z = color (e z) := by
  by_cases h : u = z
  · rw [h]
  obtain ⟨v,hv,_⟩ := T.pred u z h
  have ih := same_sign e he v z
  rw [opp hv.1, opp ((he u v).mp hv.1), neg_inj]
  exact ih
termination_by T.len u z
decreasing_by have := hv.2; omega

private theorem color_sum (X Y : Type) [Fintype X] [Fintype Y] :
    (∑ u : X ⊕ Y, color u) = size X - size Y := by
  simp [Fintype.sum_sum_type, color, size, sub_eq_add_neg]

/-- With both bipartitions sorted by size, the smaller part has an
isomorphism-invariant cardinality, even if a map can swap colors. -/
theorem sizes (h : UnsignedIso T U) (ha : size A ≤ size B) (hc : size C ≤ size D) :
    size A = size C ∧ size B = size D := by
  obtain ⟨e, he⟩ := h
  have hsum : size A + size B = size C + size D := by
    have hh := Fintype.card_congr e
    rw [Fintype.card_sum, Fintype.card_sum] at hh
    exact_mod_cast hh
  have hdiff : size A - size B = size C - size D ∨ size A - size B = -(size C - size D) := by
    rw [← color_sum, ← color_sum, ← e.sum_comp color]
    by_cases h : ∃ z, color z = color (e z)
    · obtain ⟨z, hz⟩ := h
      exact Or.inl (sum_congr rfl fun u _ => (same_sign e he u z).mpr hz)
    · right
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro u _
      have hn : color u ≠ color (e u) := fun hu => h ⟨u, hu⟩
      cases hu : e u <;> rw [hu] at hn <;> cases u <;> simp [color] at *
  omega
end UnsignedIso

namespace TwoLevel

/-- Count the branches carrying the larger of the two allowed loads. -/
private theorem larger_count {s q : ℤ} {t : A → ℕ}
    (ht : (∑ i, (t i : ℤ)) = s)
    (hq : ∀ i, (t i : ℤ) = q ∨ (t i : ℤ) = q + 1) :
    size {i : A // (t i : ℤ) = q + 1} = s - size A * q := by
  have he (i : A) : (t i : ℤ) = q + (if (t i : ℤ) = q + 1 then 1 else 0) := by
    specialize hq i
    split <;> omega
  have hh : (∑ i, (t i : ℤ)) = ∑ i, (q + if (t i : ℤ) = q + 1 then 1 else 0) :=
    sum_congr rfl (fun i _ => he i)
  rw [ht, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_boole] at hh
  unfold size
  rw [Fintype.card_subtype]
  omega

private theorem match_loads {s : ℤ} {t : A → ℕ} {u : C → ℕ}
    (ht : BalancedLeaves t s) (hu : BalancedLeaves u s) (ha : size A = size C) :
    ∃ e : A ≃ C, ∀ i, t i = u (e i) := by
  let q := s / size A
  let p (i : A) := (t i : ℤ) = q + 1
  let r (j : C) := (u j : ℤ) = q + 1
  have ht' : ∀ i, (t i : ℤ) = q ∨ (t i : ℤ) = q + 1 := ht.2
  have hu' : ∀ i, (u i : ℤ) = q ∨ (u i : ℤ) = q + 1 := by
    unfold q; rw [ha]; exact hu.2
  have hp : Fintype.card {i // p i} = Fintype.card {j // r j} := by
    have h : size {i // p i} = size {j // r j} := by
      exact (larger_count ht.1 ht').trans (by rw [ha]; exact (larger_count hu.1 hu').symm)
    exact_mod_cast h
  have hn : Fintype.card {i // ¬p i} = Fintype.card {j // ¬r j} := by
    rw [Fintype.card_subtype_compl p, Fintype.card_subtype_compl r, hp,
        show Fintype.card A = Fintype.card C by exact_mod_cast ha]
  let a := Fintype.equivOfCardEq hp
  let b := Fintype.equivOfCardEq hn
  let e := (Equiv.sumCompl p).symm.trans ((a.sumCongr b).trans (Equiv.sumCompl r))
  refine ⟨e, ?_⟩
  intro i
  obtain ⟨v,rfl⟩ := (Equiv.sumCompl p).surjective i
  simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply]
  cases v with
  | inl i =>
    change t i.val = u (a i).val
    exact_mod_cast (show (t i.val : ℤ) = (u (a i).val : ℤ) from i.property.trans (a i).property.symm)
  | inr i =>
    change t i.val = u (b i).val
    have h1 := (ht' i.val).resolve_right i.property
    have h2 := (hu' (b i).val).resolve_right (b i).property
    omega

end TwoLevel

namespace StarShape
open TwoLevel

/-- At fixed bipartition sizes every two balanced trees agree as unsigned
graphs. The central signs may be correlated with leaf counts in any way. -/
theorem iso (ht : StarShape T) (hu : StarShape U)
    (ha : size A = size C) (hb : size B = size D) : UnsignedIso T U := by
  obtain ⟨t, c, e, ht, hc, he⟩ := ht.presentation
  obtain ⟨u, d, f, hu, hd, hf⟩ := hu.presentation
  rw [← hb] at hu
  obtain ⟨g, hg⟩ := TwoLevel.match_loads ht hu ha
  let l : Leaf t ≃ Leaf u := Equiv.sigmaCongr g (fun i => finCongr (hg i))
  let r : Other t ≃ Other u := l.optionCongr
  refine UnsignedIso.of_sides g (e.symm.trans (r.trans f)) ?_
  intro i y
  obtain ⟨p, rfl⟩ := e.surjective y
  rw [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.trans_apply, ← he, ← hf]
  have hc' : c i ≠ 0 := by have := hc.1 i; omega
  have hd' : d (g i) ≠ 0 := by have := hd.1 (g i); omega
  cases p with
  | none => exact iff_of_true hc' hd'
  | some p =>
    change (if i = p.1 then -c i else 0) ≠ 0 ↔
      (if g i = g p.1 then -d (g i) else 0) ≠ 0
    simp [hc', hd']

/-- For equal orders and sorted sides, branch count exactly classifies
the unsigned isomorphism classes in the balanced family. -/
theorem iso_iff (ht : StarShape T) (hu : StarShape U)
    (ha : size A ≤ size B) (hc : size C ≤ size D)
    (hn : size A + size B = size C + size D) :
    UnsignedIso T U ↔ size A = size C :=
  ⟨fun h => (h.sizes ha hc).1, fun h => ht.iso hu h (by omega)⟩

end StarShape
end Signed
