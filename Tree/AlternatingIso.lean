import Tree.Alternating
import Tree.Extend

/-!
# An alternating tree is a path

Root the tree at a farthest vertex from an arbitrary vertex. Each successive
distance level then has exactly one vertex up until the last level. Distance
from this root supplies an explicit path numbering.
-/
namespace Signed
open Sum Finset
open scoped Classical

variable {A B : Type} [Fintype A] [Fintype B] {T : Tree A B}

private lemma attained (T : Tree A B) (u z : A ⊕ B) (m : ℕ) (hm : m ≤ T.len u z) :
    ∃ v, T.len v z = m := by
  by_cases h : m = T.len u z
  · exact ⟨u, h.symm⟩
  have ne : u ≠ z := by
    intro he
    subst u
    have := (T.diag z).1
    omega
  obtain ⟨v, hv, -⟩ := T.pred u z ne
  exact attained T v z m (by have := hv.2; omega)
termination_by T.len u z
decreasing_by have := hv.2; omega

lemma Tree.len_lt_card (T : Tree A B) (u z : A ⊕ B) : T.len u z < Fintype.card (A ⊕ B) := by
  have h : range (T.len u z+1) ⊆ univ.image (fun v => T.len v z) := by
    intro m hm
    obtain ⟨v,hv⟩ := attained T u z m (Nat.le_of_lt_succ (mem_range.mp hm))
    exact mem_image.mpr ⟨v,mem_univ _,hv⟩
  have h' := (card_le_card h).trans card_image_le
  rw [card_range, card_univ] at h'
  exact h'

namespace Alternating

private lemma one_child (h : Alternating T) {z x : A ⊕ B}
    (far : ∀ a, T.len a x ≤ T.len z x)
    {u v w : A ⊕ B} (hv : T.Down v u z) (hw : T.Down w u z) : v = w := by
  have ev := T.rev hv.1
  have ew := T.rev hw.1
  by_cases hu : u = z
  · subst u
    have hd {a : A ⊕ B} (he : weight T.edge z a ≠ 0) : T.Down z a x := by
      refine ⟨he,?_⟩
      have := T.step z a x he
      have := far a
      omega
    exact T.down_unique (hd ev) (hd ew)
  obtain ⟨p,hp,-⟩ := T.pred u z hu
  have vne : v ≠ p := by
    intro he
    subst p
    have := hv.2
    have := hp.2
    omega
  have wne : w ≠ p := by
    intro he
    subst p
    have := hw.2
    have := hp.2
    omega
  by_contra ne
  have := h u v p vne ev hp.1
  have := h u w p wne ew hp.1
  have := h u v w ne ev ew
  omega

private lemma one_per_level (h : Alternating T) {z x : A ⊕ B}
    (far : ∀ a, T.len a x ≤ T.len z x)
    (u v : A ⊕ B) (he : T.len u z = T.len v z) : u = v := by
  by_cases uz : u = z
  · subst u
    exact (T.len_zero (he.symm.trans (T.diag z).1)).symm
  have vz : v ≠ z := by
    intro he'
    subst v
    exact uz (T.len_zero (he.trans (T.diag z).1))
  obtain ⟨p,hp,-⟩ := T.pred u z uz
  obtain ⟨q,hq,-⟩ := T.pred v z vz
  have eq := one_per_level h far p q (by have := hp.2; have := hq.2; omega)
  subst q
  exact one_child h far hp hq
termination_by T.len u z
decreasing_by have := hp.2; omega

/-- An isomorphism of the underlying tree with the path on the same number
of vertices. The condition `Alternating` forces the signs on consecutive
edges in this numbering to be opposite. -/
theorem path_iso [Nonempty (A ⊕ B)] (h : Alternating T) :
    ∃ f : (A ⊕ B) ≃ Fin (Fintype.card (A ⊕ B)), ∀ u v,
      weight T.edge u v ≠ 0 ↔
        (f u).val+1 = (f v).val ∨ (f v).val+1 = (f u).val := by
  let x := Classical.arbitrary (A ⊕ B)
  obtain ⟨z,-,hz⟩ := exists_max_image univ (fun u => T.len u x) univ_nonempty
  have far (u : A ⊕ B) := hz u (mem_univ u)
  have inj := one_per_level h far
  let f : A ⊕ B → Fin (Fintype.card (A ⊕ B)) := fun u => ⟨T.len u z, T.len_lt_card u z⟩
  have bf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun u v he => inj u v (congrArg Fin.val he), (Fintype.card_fin _).symm⟩
  have adj (u v : A ⊕ B) (he : T.len u z = T.len v z + 1) : weight T.edge u v ≠ 0 := by
    have ne : u ≠ z := by
      intro he'
      subst u
      have := (T.diag z).1
      omega
    obtain ⟨p,hp,-⟩ := T.pred u z ne
    have eq := inj p v (by have := hp.2; omega)
    subst p
    exact hp.1
  refine ⟨Equiv.ofBijective f bf, fun u v => ?_⟩
  change weight T.edge u v ≠ 0 ↔ T.len u z+1 = T.len v z ∨ T.len v z+1 = T.len u z
  constructor
  · intro he
    have := T.step u v z he
    omega
  · rintro (e|e)
    · exact T.rev (adj v u e.symm)
    · exact adj u v e.symm

end Alternating
end Signed
