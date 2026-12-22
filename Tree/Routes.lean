import Tree.Model

namespace Signed
open Sum Finset
open scoped Classical
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B]
abbrev size (A : Type) [Fintype A] : ℤ := Fintype.card A
abbrev cnt {A : Type} (s : Finset A) : ℤ := s.card
namespace Tree
variable (T : Tree A B) {u v w z : A ⊕ B}
def Down (u v z : A ⊕ B) : Prop := weight T.edge u v ≠ 0 ∧ T.len u z = T.len v z + 1

lemma down_unique (h : T.Down u v z) (g : T.Down u w z) : v = w := by
  have hn : u ≠ z := by
    rintro rfl
    have := (T.diag u).1
    have := h.2
    omega
  exact (T.pred u z hn).unique h g

lemma dv (h : T.Down u v z) : T.val u z = weight T.edge u v + T.val v z := by
  rcases T.step u v z h.1 with h'|h'
  · exact h'.2
  have := h.2
  have := h'.1
  omega

lemma adj (h : weight T.edge u v ≠ 0) : T.len u v = 1 ∧ T.val u v = weight T.edge u v := by
  have := T.diag v
  rcases T.step u v v h with h'|h' <;> omega

lemma ws (u v : A ⊕ B) : weight T.edge u v = weight T.edge v u := by
  cases u <;> cases v <;> rfl

lemma rev (h : weight T.edge u v ≠ 0) : weight T.edge v u ≠ 0 := by
  rwa [T.ws v u]

lemma parity (u z : A ⊕ B) :
    (T.val u z - (Sum.elim (fun _ => (0:ℤ)) (fun _ => 1) u) +
      (Sum.elim (fun _ => (0:ℤ)) (fun _ => 1) z)) % 2 = 0 := by
  by_cases e : u = z
  · subst z; rw [(T.diag u).2]; omega
  obtain ⟨v,hv,_⟩ := T.pred u z e
  have ih := parity v z
  rw [T.dv hv]
  have hw := hv.1
  cases u with
  | inl i =>
    cases v with
    | inl => exact (hw rfl).elim
    | inr y => simp only [Sum.elim_inl, Sum.elim_inr, weight] at ih ⊢
               rcases T.unit i y hw with h | h <;> omega
  | inr y =>
    cases v with
    | inr => exact (hw rfl).elim
    | inl i => simp only [Sum.elim_inl, Sum.elim_inr, weight] at ih ⊢
               rcases T.unit i y hw with h | h <;> omega
termination_by T.len u z
decreasing_by have := hv.2; omega

lemma oddAB (i : A) (y : B) : 1 ≤ |T.val (inl i) (inr y)| := by
  have h := T.parity (inl i) (inr y)
  simp only [Sum.elim_inl, Sum.elim_inr] at h
  rw [abs_eq_max_neg]; omega

lemma evenAA (i j : A) (h : T.val (inl i) (inl j) ≠ 0) : 2 ≤ |T.val (inl i) (inl j)| := by
  have h' := T.parity (inl i) (inl j)
  simp only [Sum.elim_inl] at h'
  rw [abs_eq_max_neg]; omega

lemma extend (h : T.Down u v z) (hw : weight T.edge u w ≠ 0) (hne : w ≠ v) :
    T.Down w u z := by
  refine ⟨T.rev hw, ?_⟩
  rcases T.step u w z hw with h'|h'
  · exact (hne (T.down_unique ⟨hw,h'.1⟩ h)).elim
  exact h'.1

lemma two (h : weight T.edge u v ≠ 0) (g : weight T.edge u w ≠ 0) (ne : v ≠ w) :
    T.Down v u w ∧ T.val v w = weight T.edge u v + weight T.edge u w := by
  have hv := T.extend (z:=w) (u:=u) (v:=w)
    ⟨g,by rw [(T.adj g).1,(T.diag w).1]⟩ h ne
  exact ⟨hv,by rw [T.dv hv, T.ws v u, (T.adj g).2]⟩

lemma ab_bound : size A * size B ≤ ∑ i : A, ∑ y : B, |T.val (inl i) (inr y)| := by
  simpa [size] using sum_le_sum (s:=univ) (fun i _ =>
    sum_le_sum (s:=univ) (fun y _ => T.oddAB i y))

end Tree
end
end Signed
