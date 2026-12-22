import Tree.Unmixed
import Tree.Row
import Tree.MixedFinish
import Tree.AttainRigidity
import Tree.AttainIso
import Tree.Alternating

/-!
The classification for the distance model. The only restrictions on the
two parts are a positive smaller side and the choice to list it first.
-/
namespace Signed
variable {A B : Type} [Fintype A] [Fintype B]

/-- At the transition order both alternatives are allowed. -/
def Winner (T : Tree A B) : Prop :=
  (size A + size B ≤ 29 ∧ Alternating T) ∨
  (29 ≤ size A + size B ∧ Wins (size A + size B) (size A) ∧ StarShape T)

theorem model_minimum (T : Tree A B) (ha : 1 ≤ size A) (hab : size A ≤ size B) :
    2 * M (size A + size B) ≤ score2 T ∧
    (score2 T = 2 * M (size A + size B) ↔ Winner T) := by
  haveI : Nonempty A := Fintype.card_pos_iff.mp (by unfold size at ha; omega)
  haveI : Nonempty B := Fintype.card_pos_iff.mp (by unfold size at ha hab; omega)
  have lower : 2 * M (size A + size B) ≤ score2 T ∧
      (score2 T = 2 * M (size A + size B) → Winner T) := by
    by_cases h : size B ≤ size A + 1
    · obtain ⟨hl,he⟩ := balanced T ha hab h
      exact ⟨hl, fun eq => Or.inl (he.mp eq)⟩
    have hu : size A + 2 ≤ size B := by omega
    by_cases hm : ∃ i, 0 < T.x i
    · have hlt := T.exclude_mixed ha hu hm T.row_bound
      exact ⟨hlt.le, fun eq => (ne_of_lt hlt eq.symm).elim⟩
    have hx : ∀ i, T.x i = 0 := by
      intro i
      have := T.nx i
      have : ¬ 0 < T.x i := fun hi => hm ⟨i,hi⟩
      omega
    obtain ⟨hl,he⟩ := T.plain_bound hu hx
    refine ⟨hl, ?_⟩
    intro eq
    obtain ⟨hn, hw, ht, hs, hmaj, hb, hz⟩ := he eq
    exact Or.inr ⟨hn, hw, T.rigidity ht hs hmaj hb hz⟩
  refine ⟨lower.1,lower.2,?_⟩
  rintro (⟨hn,h⟩|⟨hn,hw,h⟩)
  · exact (balanced T ha hab h.size_bound).2.mpr ⟨hn,h⟩
  · rw [h.score, ((wins_iff hn).mp hw).2.2]

theorem realized_min {n : ℤ} (hn : 2 ≤ n) : Realized n (M n) := by
  by_cases h : n < 29
  · rw [M, if_pos h]
    exact attain_path n hn
  obtain ⟨h₁,h₂,h₃⟩ := (wins_iff (n:=n) (by omega)).mp (pick_wins (by omega))
  exact h₃ ▸ attain_star n (pick n) h₁ h₂

theorem realized_lower {n m : ℤ} (h : Realized n m) : M n ≤ m := by
  obtain ⟨A,B,FA,FB,T,ha,hab,hs,he⟩ := h
  have le := (model_minimum T (by unfold size; omega) (by unfold size; omega)).1
  unfold size at le
  rw [hs,he] at le
  omega
end Signed
