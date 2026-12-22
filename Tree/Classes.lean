import Tree.Minimum
import Tree.AttainAlternating
import Tree.AttainUnique
import Tree.BranchTies

/-! Classify the underlying unsigned shapes by the size of their smaller
bipartition class. The path has code n/2 and the other shapes have code k. -/
namespace Signed
variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
variable {T : Tree A B} {U : Tree C D}

def Code (n k : ℤ) : Prop :=
  (n ≤ 29 ∧ k = n / 2) ∨ (29 ≤ n ∧ Wins n k)

theorem Winner.code (ht : Winner T) (ha : 1 ≤ size A) (hab : size A ≤ size B) :
    Code (size A + size B) (size A) := by
  haveI : Nonempty B := Fintype.card_pos_iff.mp (by unfold size at ha hab; omega)
  rcases ht with ⟨hn,h⟩|⟨hn,hw,_⟩
  · have := h.size_bound
    exact Or.inl ⟨hn,by omega⟩
  · exact Or.inr ⟨hn,hw⟩

theorem Winner.iso_iff (ht : Winner T) (hu : Winner U)
    (ha : 1 ≤ size A) (hab : size A ≤ size B)
    (hc : 1 ≤ size C) (hcd : size C ≤ size D)
    (hn : size A + size B = size C + size D) :
    UnsignedIso T U ↔ size A = size C := by
  haveI : Nonempty A := Fintype.card_pos_iff.mp (by unfold size at ha; omega)
  haveI : Nonempty B := Fintype.card_pos_iff.mp (by unfold size at ha hab; omega)
  haveI : Nonempty C := Fintype.card_pos_iff.mp (by unfold size at hc; omega)
  haveI : Nonempty D := Fintype.card_pos_iff.mp (by unfold size at hc hcd; omega)
  refine ⟨fun h => (h.sizes hab hcd).1, ?_⟩
  intro he
  rcases ht with ⟨_,h⟩|⟨hn₁,hw₁,h⟩ <;> rcases hu with ⟨_,g⟩|⟨hn₂,hw₂,g⟩
  · exact h.iso g hn
  · have := h.size_bound
    have := Branch.bounds hn₂ hw₂
    omega
  · have := g.size_bound
    have := Branch.bounds hn₁ hw₁
    omega
  · exact h.iso g he (by omega)

/-- Every listed code has a witness, including both codes at every tie. -/
theorem code_witness {n k : ℤ} (hn : 2 ≤ n) (h : Code n k) :
    ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (T : Tree A B),
      1 ≤ size A ∧ size A ≤ size B ∧ size A + size B = n ∧
      size A = k ∧ Winner T := by
  have mk : ∀ {A B : Type} [Fintype A] [Fintype B] (T : Tree A B),
      1 ≤ size A → size A ≤ size B → size A + size B = n →
      score2 T = 2*M n → Winner T := by
    intro A B FA FB T ha hb he hs
    exact (model_minimum T ha hb).2.mp (by rw [he,hs])
  rcases h with ⟨hn',hk⟩|⟨hn',hw⟩
  · let a := (n/2).toNat
    let b := (n-n/2).toNat
    have hab : a ≤ b := by unfold a b; omega
    have hb : b ≤ a+1 := by unfold a b; omega
    have hs : (a : ℤ) + b = n := by unfold a b; omega
    have ha : 1 ≤ size (Fin a) := by simp only [size,Fintype.card_fin]; omega
    have hle : size (Fin a) ≤ size (Fin b) := by simp [size,hab]
    have he : size (Fin a) + size (Fin b) = n := by simpa [size] using hs
    refine ⟨Fin a,Fin b,inferInstance,inferInstance,AlternatingPath.tree hab hb,
      ha,hle,he,by simp only [size,Fintype.card_fin]; unfold a; omega,mk _ ha hle he ?_⟩
    rw [AlternatingPath.score,hs,(path_compare hn).2.mpr hn']
  obtain ⟨hk, hkn, hf⟩ := (wins_iff hn').mp hw
  let A := Fin k.toNat
  have ha : size A = k := by unfold A size; rw [Fintype.card_fin]; omega
  haveI : Nonempty A := Fintype.card_pos_iff.mp (by unfold size at ha; omega)
  obtain ⟨t, ht⟩ := TwoLevel.exists_leaves A (show 0 ≤ n-k-1 by omega)
  obtain ⟨c, hc⟩ := TwoLevel.exists_signs A
  have hb : size (TwoLevel.Other t) = n-k-1+1 := TwoLevel.card_other ht
  refine ⟨A,TwoLevel.Other t,inferInstance,inferInstance,TwoLevel.tree t c hc.1,
    by omega,by omega,by omega,ha,mk _ (by omega) (by omega) (by omega) ?_⟩
  unfold size at ha
  rw [TwoLevel.score hc ht,ha,show k+(n-k-1+1) = n by omega,hf]

/-- At the transition the two codes are 14 (the path) and 6. -/
theorem code29 (k : ℤ) : Code 29 k ↔ k = 14 ∨ k = 6 := by
  have h : root 29 = 5 := by
    have hr : Nat.sqrt 29 = 5 := (Nat.eq_sqrt'.2 (by decide)).symm
    unfold root
    change (Nat.sqrt 29 : ℤ) = 5
    rw [hr]; rfl
  unfold Code Wins
  rw [h]
  norm_num [cut]
end Signed
