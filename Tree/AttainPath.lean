import Tree.Model
import Tree.AttainArithmetic

/-! The alternating path with the even positions on the B side. -/
namespace Signed
open Sum

namespace AlternatingPath
variable {a b : ℕ}

def pos : Fin a ⊕ Fin b → ℕ
  | inl i => 2 * i.val + 1
  | inr j => 2 * j.val

def len (u v : Fin a ⊕ Fin b) : ℕ := pos u - pos v + (pos v - pos u)

def edge (i : Fin a) (j : Fin b) : ℤ :=
  if i.val = j.val then 1 else if i.val + 1 = j.val then -1 else 0

def val : Fin a ⊕ Fin b → Fin a ⊕ Fin b → ℤ
  | inl i, inr j => if j.val ≤ i.val then 1 else -1
  | inr j, inl i => if j.val ≤ i.val then 1 else -1
  | _, _ => 0

theorem pos_inj : Function.Injective (pos (a := a) (b := b)) := by
  intro u v
  cases u <;> cases v <;> simp only [pos, inl.injEq, inr.injEq, Fin.ext_iff] <;> omega

theorem pos_lt (ha : a ≤ b) (hb : b ≤ a + 1) (u : Fin a ⊕ Fin b) :
    pos u < a + b := by
  cases u <;> simp only [pos] <;> omega

theorem pos_surj (ha : a ≤ b) (hb : b ≤ a + 1) {m : ℕ} (hm : m < a + b) :
    ∃ u : Fin a ⊕ Fin b, pos u = m := by
  by_cases he : m % 2 = 0
  · exact ⟨inr ⟨m/2, by omega⟩, by simp only [pos]; omega⟩
  · exact ⟨inl ⟨m/2, by omega⟩, by simp only [pos]; omega⟩

theorem edge_iff (u v : Fin a ⊕ Fin b) :
    weight edge u v ≠ 0 ↔ pos u + 1 = pos v ∨ pos v + 1 = pos u := by
  cases u <;> cases v <;> simp only [weight, edge, pos] <;> (try split_ifs) <;> omega

private theorem stepLR (i : Fin a) (j : Fin b) (z : Fin a ⊕ Fin b)
    (he : edge i j ≠ 0) :
    (len (inl i) z = len (inr j) z + 1 ∧ val (inl i) z = edge i j + val (inr j) z) ∨
    (len (inr j) z = len (inl i) z + 1 ∧ val (inr j) z = edge i j + val (inl i) z) := by
  cases z <;> simp only [edge, len, pos, val] at * <;> split_ifs at * <;> omega

/-- Alternating signs on successive edges give zero on even paths
and the sign of the first edge on odd paths. -/
def tree (ha : a ≤ b) (hb : b ≤ a + 1) : Tree (Fin a) (Fin b) where
  edge := edge
  unit := by
    intro i j
    unfold edge
    split_ifs <;> simp
  len := len
  val := val
  lsym u v := Nat.add_comm _ _
  vsym := by intro u v; cases u <;> cases v <;> rfl
  diag := by intro u; cases u <;> simp [len, val]
  step := by
    rintro (i|j) (i'|j') z h
    · exact (h rfl).elim
    · exact stepLR i j' z h
    · exact (stepLR i' j z h).symm
    · exact (h rfl).elim
  pred := by
    intro u z h
    have hu := pos_lt ha hb u
    have hz := pos_lt ha hb z
    have hn : pos u ≠ pos z := fun eq => h (pos_inj eq)
    let m := if pos u < pos z then pos u + 1 else pos u - 1
    have hm : m < a + b := by unfold m; split <;> omega
    obtain ⟨v, hv⟩ := pos_surj ha hb hm
    unfold m at hv
    refine ⟨v, ?_, ?_⟩
    · dsimp only
      rw [edge_iff]
      unfold len
      split at hv <;> omega
    · intro w hw
      rw [edge_iff] at hw
      apply pos_inj
      unfold len at hw
      split at hv <;> omega

theorem score (ha : a ≤ b) (hb : b ≤ a + 1) :
    score2 (tree ha hb) = 2 * P ((a : ℤ) + b) := by
  have hv (i : Fin a) (j : Fin b) : |val (inl i) (inr j)| = 1 := by
    simp only [val]
    split <;> simp
  rw [← path_product (by omega : (a : ℤ) ≤ b) (by omega)]
  simp only [score2, tree]
  simp_rw [hv]
  simp [val]

end AlternatingPath

theorem attain_path (n : ℤ) (hn : 2 ≤ n) : Realized n (P n) := by
  let a := (n / 2).toNat
  let b := (n - n / 2).toNat
  have ha : a ≤ b := by unfold a b; omega
  have hb : b ≤ a + 1 := by unfold a b; omega
  have he : (a : ℤ) + b = n := by unfold a b; omega
  refine ⟨Fin a, Fin b, inferInstance, inferInstance, AlternatingPath.tree ha hb,
    ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_fin]; omega
  · simpa only [Fintype.card_fin] using ha
  · simpa only [Fintype.card_fin] using he
  · rw [AlternatingPath.score, he]
end Signed
