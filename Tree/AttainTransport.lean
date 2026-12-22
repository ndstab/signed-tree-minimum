import Tree.AttainForm

/-!
Adjacency determines length and signed adjacency determines all path sums.
In particular these quantities cannot be changed by varying a path table.
-/
namespace Signed
open Sum Finset
variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
variable {T : Tree A B} {U : Tree C D}

namespace Tree

theorem len_le_map (f : A ⊕ B → C ⊕ D)
    (hf : ∀ u v, weight T.edge u v ≠ 0 → weight U.edge (f u) (f v) ≠ 0) (u z : A ⊕ B) :
    U.len (f u) (f z) ≤ T.len u z := by
  by_cases h : u = z
  · subst z; rw [(U.diag _).1]; exact Nat.zero_le _
  obtain ⟨v,hv,_⟩ := T.pred u z h
  have ih := len_le_map f hf v z
  have hlen := hv.2
  rcases U.step (f u) (f v) (f z) (hf u v hv.1) with h'|h' <;> omega
termination_by T.len u z
decreasing_by have := hv.2; omega

theorem len_of_iso (e : (A ⊕ B) ≃ (C ⊕ D))
    (he : ∀ u v, weight T.edge u v ≠ 0 ↔ weight U.edge (e u) (e v) ≠ 0) (u z : A ⊕ B) :
    T.len u z = U.len (e u) (e z) := by
  have hs : ∀ u v, weight U.edge u v ≠ 0 → weight T.edge (e.symm u) (e.symm v) ≠ 0 := by
    intro u v
    simpa only [e.apply_symm_apply] using (he (e.symm u) (e.symm v)).mpr
  apply le_antisymm
  · simpa only [e.symm_apply_apply] using len_le_map e.symm hs (e u) (e z)
  · exact len_le_map e (fun x y => (he x y).mp) u z

theorem val_of_iso (e : (A ⊕ B) ≃ (C ⊕ D))
    (he : ∀ u v, weight T.edge u v = weight U.edge (e u) (e v)) (u z : A ⊕ B) :
    T.val u z = U.val (e u) (e z) := by
  by_cases h : u = z
  · subst z; rw [(U.diag _).2, (T.diag _).2]
  obtain ⟨v,hv,_⟩ := T.pred u z h
  have ih := val_of_iso e he v z
  have hl := len_of_iso (T := T) (U := U) e (fun i j => by rw [he i j])
  have hd : U.Down (e u) (e v) (e z) := by
    unfold Down
    rw [← he, ← hl, ← hl]
    exact hv
  rw [T.dv hv, U.dv hd, ih, he]
termination_by T.len u z
decreasing_by have := hv.2; omega

theorem score2_of_iso (e : A ≃ C) (f : B ≃ D)
    (he : ∀ i y, T.edge i y = U.edge (e i) (f y)) :
    score2 T = score2 U := by
  have hw (u v : A ⊕ B) :
      weight T.edge u v = weight U.edge (e.sumCongr f u) (e.sumCongr f v) := by
    rcases u with i|y <;> rcases v with j|z
    · rfl
    · exact he i z
    · exact he j y
    · rfl
  have hv := val_of_iso (T := T) (U := U) (e.sumCongr f) hw
  unfold score2
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · exact Fintype.sum_equiv e _ _ fun i =>
      Fintype.sum_equiv e _ _ fun j => congrArg abs (hv (inl i) (inl j))
  · exact congrArg (2 * ·) (Fintype.sum_equiv e _ _ fun i =>
      Fintype.sum_equiv f _ _ fun y => congrArg abs (hv (inl i) (inr y)))
  · exact Fintype.sum_equiv f _ _ fun y =>
      Fintype.sum_equiv f _ _ fun z => congrArg abs (hv (inr y) (inr z))
end Tree

namespace UnsignedIso

theorem of_sides (e : A ≃ C) (f : B ≃ D)
    (he : ∀ i y, T.edge i y ≠ 0 ↔ U.edge (e i) (f y) ≠ 0) : UnsignedIso T U := by
  refine ⟨e.sumCongr f, ?_⟩
  rintro (i|y) (j|z)
  · rfl
  · exact he i z
  · exact he j y
  · rfl

theorem symm (h : UnsignedIso T U) : UnsignedIso U T := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, fun u v => by
    simpa only [e.apply_symm_apply] using (he (e.symm u) (e.symm v)).symm⟩

theorem trans {G H : Type} [Fintype G] [Fintype H] {V : Tree G H}
    (h : UnsignedIso T U) (h' : UnsignedIso U V) : UnsignedIso T V := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := h'
  exact ⟨e.trans f, fun u v => (he u v).trans (hf (e u) (e v))⟩
end UnsignedIso
end Signed
