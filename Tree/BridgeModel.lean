import Tree.BridgePath

/-!
# From a standard signed tree to the two-part model
-/
namespace Signed

open SimpleGraph Sum Finset
noncomputable section

variable {V A B : Type} {G : SimpleGraph V} {w : V → V → ℤ}

namespace Bridge

/-- Distances from one vertex split a nontrivial tree into two nonempty parts.
Use the smaller part first. -/
lemma split [Fintype V] (h : G.IsTree) (hn : 2 ≤ Fintype.card V) :
    ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (e : A ⊕ B ≃ V),
    0 < Fintype.card A ∧ Fintype.card A ≤ Fintype.card B ∧
    (∀ i j, ¬ G.Adj (e (inl i)) (e (inl j))) ∧
    (∀ y z, ¬ G.Adj (e (inr y)) (e (inr z))) := by
  classical
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨x, y, ne⟩ := exists_pair_ne V
  obtain ⟨z, ⟨a, _⟩, _⟩ := route_pred h ne
  let p (u : V) := (route h u x).length % 2 = 0
  let e := Equiv.sumCompl p
  have opp : ∀ {i j : V}, G.Adj i j → (p i ↔ ¬ p j) := by
    intro i j ha
    have := route_len_step h ha x
    unfold p
    omega
  have px : p x := by unfold p; rw [route_self]; rfl
  have pz : ¬ p z := (opp a).mp px
  have ha : 0 < Fintype.card {u // p u} := Fintype.card_pos_iff.mpr ⟨⟨x, px⟩⟩
  have hb : 0 < Fintype.card {u // ¬ p u} := Fintype.card_pos_iff.mpr ⟨⟨z, pz⟩⟩
  have la : ∀ i j, ¬ G.Adj (e (inl i)) (e (inl j)) :=
    fun i j hij => (opp hij).mp i.property j.property
  have lb : ∀ i j, ¬ G.Adj (e (inr i)) (e (inr j)) :=
    fun i j hij => i.property ((opp hij).mpr j.property)
  rcases le_total (Fintype.card {u // p u}) (Fintype.card {u // ¬ p u}) with le | le
  · exact ⟨_, _, _, _, e, ha, le, la, lb⟩
  · exact ⟨_, _, _, _, (Equiv.sumComm _ _).trans e, hb, le, lb, la⟩

private def edges (w : V → V → ℤ) (e : A ⊕ B ≃ V) (i : A) (y : B) : ℤ :=
  w (e (inl i)) (e (inr y))

variable (h : G.IsTree) (hw : IsSigning G w) (e : A ⊕ B ≃ V)
    (la : ∀ i j, ¬ G.Adj (e (inl i)) (e (inl j)))
    (lb : ∀ y z, ¬ G.Adj (e (inr y)) (e (inr z)))

include hw la lb in
private lemma edges_eq (u v : A ⊕ B) : weight (edges w e) u v = w (e u) (e v) := by
  cases u with
  | inl i =>
    cases v with
    | inl j => exact (hw.off _ _ (la i j)).symm
    | inr y => rfl
  | inr y =>
    cases v with
    | inl i => exact hw.symm _ _
    | inr z => exact (hw.off _ _ (lb y z)).symm

variable [Fintype A] [Fintype B]

private def model : Tree A B where
  edge := edges w e
  unit i y hs := hw.unit _ _ ((hw.adj_iff _ _).mpr hs)
  len u z := (route h (e u) (e z)).length
  val u z := walkSum w (route h (e u) (e z))
  lsym u z := by rw [route_rev h (e u), Walk.length_reverse]
  vsym u z := by rw [route_rev h (e u), walkSum_reverse hw]
  diag u := by rw [route_self]; simp [walkSum]
  step u v z he := by
    rw [edges_eq hw e la lb] at he ⊢
    have a := (hw.adj_iff _ _).mpr he
    rcases route_step h a (e z) with heq | heq
    · left; rw [heq, Walk.length_cons, walkSum_cons]; exact ⟨rfl, rfl⟩
    · right; rw [heq, Walk.length_cons, walkSum_cons, hw.symm (e v)]; exact ⟨rfl, rfl⟩
  pred u z ne := by
    obtain ⟨y, ⟨hy, hl⟩, hu⟩ := route_pred h (e.injective.ne ne)
    refine ⟨e.symm y, ?_, ?_⟩
    · dsimp only
      rw [edges_eq hw e la lb, e.apply_symm_apply]
      exact ⟨(hw.adj_iff _ _).mp hy, hl⟩
    · rintro v ⟨hv, hv'⟩
      rw [edges_eq hw e la lb] at hv
      apply e.injective
      rw [e.apply_symm_apply]
      exact hu _ ⟨(hw.adj_iff _ _).mpr hv, hv'⟩

end Bridge

lemma score2_eq_sum [Fintype A] [Fintype B] (T : Tree A B) :
    score2 T = ∑ u, ∑ v, |T.val u v| := by
  have hc : (∑ y : B, ∑ i : A, |T.val (inr y) (inl i)|) =
      ∑ i : A, ∑ y : B, |T.val (inl i) (inr y)| := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => congrArg (|·|) (T.vsym _ _)
  simp only [Fintype.sum_sum_type, sum_add_distrib, hc, score2]
  ring

/-- Reindex the original vertices by the two parts. Both signed and ordinary
lengths agree on every simple path, and the total score is unchanged. -/
theorem graph_bridge [Fintype V] (h : G.IsTree) (hw : IsSigning G w)
    (hn : 2 ≤ Fintype.card V) :
    ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (T : Tree A B) (e : A ⊕ B ≃ V),
    0 < Fintype.card A ∧ Fintype.card A ≤ Fintype.card B ∧
    Fintype.card A + Fintype.card B = Fintype.card V ∧
    (∀ u v, weight T.edge u v = w (e u) (e v)) ∧
    (∀ u v, T.len u v = (route h (e u) (e v)).length) ∧
    (∀ u v, T.val u v = walkSum w (route h (e u) (e v))) ∧
    score2 T = index2 h w := by
  obtain ⟨A, B, FA, FB, e, ha, le, la, lb⟩ := Bridge.split h hn
  let T := Bridge.model h hw e la lb
  refine ⟨A, B, FA, FB, T, e, ha, le, ?_, Bridge.edges_eq hw e la lb,
    fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  · rw [← Fintype.card_sum]
    exact Fintype.card_congr e
  · rw [score2_eq_sum]
    unfold index2
    rw [← e.sum_comp (fun x => ∑ z : V, |walkSum w (route h x z)|)]
    exact sum_congr rfl fun u _ => e.sum_comp (fun z => |walkSum w (route h (e u) z)|)

end

end Signed
