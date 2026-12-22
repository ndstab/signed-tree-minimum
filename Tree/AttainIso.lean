import Tree.AttainTransport
import Tree.Attain

/-!
The intrinsic shape gives an explicit signed isomorphism to a construction.
The score and uniqueness up to unsigned isomorphism then follow.
-/
namespace Signed
open Sum Finset
open scoped Classical
variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
variable {T : Tree A B} {U : Tree C D}

namespace StarShape
open TwoLevel

/-- Label each branch's leaves by consecutive integers independently. -/
theorem presentation (h : StarShape T) :
    ∃ (t : A → ℕ) (c : A → ℤ) (e : Other t ≃ B), BalancedLeaves t (size B - 1) ∧
      BalancedSigns c ∧ ∀ i y, edge c i y = T.edge i (e y) := by
  obtain ⟨o, ho, hp, hn, hs, ht⟩ := h
  let L (i : A) := {y : B // T.edge i y ≠ 0 ∧ y ≠ o}
  let t (i : A) := Fintype.card (L i)
  let c (i : A) := T.edge i o
  let g (i : A) : Fin (t i) ≃ L i := (Fintype.equivFin (L i)).symm
  let f : Other t → B := fun p => match p with
    | none => o
    | some ⟨i, j⟩ => (g i j).val
  have hf : Function.Bijective f := by
    constructor
    · rintro (_|⟨i, j⟩) (_|⟨i', j'⟩) he
      · rfl
      · exact ((g i' j').property.2 he.symm).elim
      · exact ((g i j).property.2 he).elim
      · change (g i j).val = (g i' j').val at he
        have h : i = i' := (hp _ (g i j).property.2).unique (g i j).property.1
          (by rw [he]; exact (g i' j').property.1)
        subst i'
        have h : j = j' := (g i).injective (Subtype.ext he)
        rw [h]
    · intro y
      by_cases hy : y = o
      · exact ⟨none, hy.symm⟩
      obtain ⟨i, hi, -⟩ := hp y hy
      let p : L i := ⟨y, hi, hy⟩
      refine ⟨some ⟨i, (g i).symm p⟩, ?_⟩
      change (g i ((g i).symm p)).val = y
      rw [Equiv.apply_symm_apply]
  let e := Equiv.ofBijective f hf
  refine ⟨t, c, e, ⟨?_, ?_⟩, ⟨fun i => T.unit i o (ho i), hs⟩, ?_⟩
  · have hc : (Fintype.card (Other t) : ℤ) = size B :=
      congrArg Nat.cast (Fintype.card_congr e)
    simp [Other, Leaf, Nat.cast_sum] at hc
    omega
  · intro i
    have hm : o ∈ univ.filter (fun y => T.edge i y ≠ 0) := by simp [ho]
    have hi : t i + 1 = (univ.filter fun y => T.edge i y ≠ 0).card := by
      unfold t L
      rw [Fintype.card_subtype, ← filter_filter, filter_ne']
      exact card_erase_add_one hm
    have he : (t i : ℤ) = ((univ.filter fun y => T.edge i y ≠ 0).card : ℤ) - 1 := by omega
    rw [he]
    exact ht i
  · rintro i (_|⟨j, l⟩)
    · rfl
    change (if i = j then -T.edge i o else 0) = T.edge i (g j l).val
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl]
      exact (hn i _ (g i l).property.2 (g i l).property.1).symm
    · rw [if_neg hij]
      by_contra hw
      exact hij ((hp _ (g j l).property.2).unique (Ne.symm hw) (g j l).property.1)

theorem score (h : StarShape T) : score2 T = 2 * F (size A + size B) (size A) := by
  obtain ⟨t, c, e, ht, hc, he⟩ := h.presentation
  have hw := Tree.score2_of_iso (T := tree t c hc.1) (U := T) (Equiv.refl A) e he
  rw [← hw, TwoLevel.score hc ht, sub_add_cancel]

end StarShape
end Signed
