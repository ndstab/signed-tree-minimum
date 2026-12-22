import Tree.BridgeReverse

/-!
# The ordinary unordered-pair index

The sum here runs over `Sym2 V` with its diagonal removed. The factor of two
relating it to `index2` comes from the two ordered representatives of every
distinct unordered pair. Both directions of the graph bridge preserve this
score.
-/

namespace Signed

open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {w : V → V → ℤ}

/-- Absolute signed distance on unordered vertex pairs. -/
def pairCost (h : G.IsTree) (hw : IsSigning G w) : Sym2 V → ℤ :=
  Sym2.lift ⟨fun x y => |walkSum w (route h x y)|, by
    intro x y
    dsimp only
    rw [route_rev h x y, walkSum_reverse hw]⟩

lemma pairCost_mk (h : G.IsTree) (hw : IsSigning G w) (x y : V) :
    pairCost h hw s(x, y) = |walkSum w (route h x y)| := rfl

/-- The signed Wiener index of an ordinary finite tree. -/
def wiener [Fintype V] (h : G.IsTree) (hw : IsSigning G w) : ℤ :=
  ∑ e : Sym2 V with ¬ e.IsDiag, pairCost h hw e

theorem index2_eq_twice [Fintype V] (h : G.IsTree) (hw : IsSigning G w) :
    index2 h w = 2 * wiener h hw := by
  let f (p : V × V) := |walkSum w (route h p.1 p.2)|
  have ho : index2 h w = ∑ p, f p := (Fintype.sum_prod_type f).symm
  unfold wiener
  rw [ho, ← sum_fiberwise univ Sym2.mk f, sum_filter, mul_sum]
  refine sum_congr rfl ?_
  intro e _
  induction e using Sym2.ind with
  | _ x y =>
    have hf : (univ.filter fun p : V × V => Sym2.mk p = s(x, y)) = {(x, y), (y, x)} := by
      ext ⟨a, b⟩
      simp
    rw [hf]
    by_cases hxy : x = y
    · subst y
      simp [f, route_self, walkSum]
    · have hne : (x, y) ≠ (y, x) := fun he => hxy (congrArg Prod.fst he)
      have hd : ¬ s(x, y).IsDiag := mt Sym2.mk_isDiag_iff.mp hxy
      have hyx : f (y, x) = pairCost h hw s(x, y) := by
        rw [Sym2.eq_swap]
        rfl
      rw [sum_pair hne, if_pos hd, hyx, two_mul]
      rfl

/-- Existential formulation over ordinary finite signed trees. -/
def GraphRealized (n m : ℤ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (w : V → V → ℤ)
    (h : G.IsTree) (hw : IsSigning G w), (Fintype.card V : ℤ) = n ∧ wiener h hw = m

/-- Model attainments give actual graphs of exactly the prescribed order. -/
theorem Realized.to_graph {n m : ℤ} (hr : Realized n m) : GraphRealized n m := by
  obtain ⟨A, B, FA, FB, T, ha, _, hn, hs⟩ := hr
  refine ⟨A ⊕ B, inferInstance, T.graph, weight T.edge, T.graph_tree ha, T.signing, ?_, ?_⟩
  · rw [Fintype.card_sum, Nat.cast_add, hn]
  · have he := index2_eq_twice (T.graph_tree ha) T.signing
    rw [T.graph_score ha, hs] at he
    omega

/-- The two formulations have exactly the same attainable scores. -/
theorem graph_realized_iff {n m : ℤ} (hn : 2 ≤ n) : GraphRealized n m ↔ Realized n m := by
  refine ⟨?_, Realized.to_graph⟩
  rintro ⟨V, FV, G, w, h, hw, hcard, hscore⟩
  obtain ⟨A, B, FA, FB, T, e, ha, le, hsize, _, _, _, hs⟩ := graph_bridge h hw (by omega)
  exact ⟨A, B, FA, FB, T, ha, le, by omega, by rw [hs, index2_eq_twice h hw, hscore]⟩

end
end Signed
