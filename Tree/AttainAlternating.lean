import Tree.AlternatingIso
import Tree.AttainForm

/-! Uniqueness of the underlying alternating path at fixed order. -/
namespace Signed.Alternating
variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

theorem iso {T : Tree A B} {U : Tree C D} [Nonempty A] [Nonempty C]
    (ht : Alternating T) (hu : Alternating U) (hn : size A + size B = size C + size D) :
    UnsignedIso T U := by
  obtain ⟨e, he⟩ := ht.path_iso
  obtain ⟨f, hf⟩ := hu.path_iso
  have hc : Fintype.card (A ⊕ B) = Fintype.card (C ⊕ D) := by
    rw [Fintype.card_sum, Fintype.card_sum]
    exact_mod_cast hn
  refine ⟨e.trans ((finCongr hc).trans f.symm), fun u v => ?_⟩
  rw [he, hf]
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

end Signed.Alternating
