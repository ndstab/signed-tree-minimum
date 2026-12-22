import Tree.Classes
import Tree.Bridge

/-!
# The minimum signed Wiener index, over all trees

This file uses mathlib's ordinary undirected simple graphs and IsTree.
A score is the sum over unordered distinct pairs of the absolute sum of edge
weights on the unique simple path. No restriction on diameter, rooting,
shape, bipartition, or signs is imposed on the input tree.
-/
namespace Signed
open SimpleGraph
noncomputable section

/-- Attainment and the universal lower bound in one statement. -/
theorem exact_minimum {n : ℤ} (hn : 2 ≤ n) :
    IsLeast {m : ℤ | GraphRealized n m} (M n) :=
  ⟨(realized_min hn).to_graph, fun _ h => realized_lower ((graph_realized_iff hn).mp h)⟩

variable {V W : Type} [Fintype V] [Fintype W]
  {G : SimpleGraph V} {G' : SimpleGraph W} {w : V → V → ℤ} {w' : W → W → ℤ}

theorem lower_bound (h : G.IsTree) (hw : IsSigning G w) (hn : 2 ≤ Fintype.card V) :
    M (size V) ≤ wiener h hw := by
  apply (exact_minimum (n:=size V) (by unfold size; omega)).2
  exact ⟨V,inferInstance,G,w,h,hw,rfl,rfl⟩

/-- The signed weight matrix, after relabeling, has one of the explicit
shapes in Winner. This definition contains no optimization predicate. -/
def HasShape (w : V → V → ℤ) (k : ℤ) : Prop :=
  ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (T : Tree A B) (e : A ⊕ B ≃ V),
    1 ≤ size A ∧ size A ≤ size B ∧ size A = k ∧ Winner T ∧
    ∀ x y, weight T.edge x y = w (e x) (e y)

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
lemma parts (e : A ⊕ B ≃ V) : size A + size B = size V := by
  unfold size
  rw [← Nat.cast_add, ← Fintype.card_sum, Fintype.card_congr e]

theorem HasShape.code {k : ℤ} (hs : HasShape w k) : Code (size V) k := by
  obtain ⟨A,B,FA,FB,T,e,ha,hb,rfl,ht,_⟩ := hs
  rw [← parts e]
  exact ht.code ha hb

private theorem score_transfer (T : Tree A B) (U : Tree C D) (e : A ⊕ B ≃ C ⊕ D)
    (he : ∀ x y, weight T.edge x y = weight U.edge (e x) (e y)) :
    score2 T = score2 U := by
  rw [score2_eq_sum, score2_eq_sum]
  exact Fintype.sum_equiv e _ _ fun u =>
    Fintype.sum_equiv e _ _ fun v => congrArg abs (Tree.val_of_iso e he u v)

/-- Exact equality characterization, including the boundary order 29. -/
theorem equality_iff (h : G.IsTree) (hw : IsSigning G w) (hn : 2 ≤ Fintype.card V) :
    wiener h hw = M (size V) ↔ ∃ k, HasShape w k := by
  obtain ⟨A,B,FA,FB,T,e,ha,hb,_,hwt,_,_,hs⟩ := graph_bridge h hw hn
  rw [index2_eq_twice h hw] at hs
  have ha' : 1 ≤ size A := by unfold size; omega
  have hb' : size A ≤ size B := by unfold size; omega
  constructor
  · intro hm
    refine ⟨size A,A,B,FA,FB,T,e,ha',hb',rfl,(model_minimum T ha' hb').2.mp ?_,hwt⟩
    rw [hs, hm, parts e]
  · rintro ⟨_,C,D,FC,FD,U,f,hc,hd,_,hu,hwu⟩
    have hscore := (model_minimum U hc hd).2.mpr hu
    rw [parts f] at hscore
    have hsu : score2 T = score2 U := by
      apply score_transfer T U (e.trans f.symm)
      intro x y
      simp only [hwt,hwu,Equiv.trans_apply,Equiv.apply_symm_apply]
    omega

/-- Every permitted shape code occurs. -/
theorem attain_code {n k : ℤ} (hn : 2 ≤ n) (hk : Code n k) :
    ∃ (X : Type) (_ : Fintype X) (G : SimpleGraph X) (w : X → X → ℤ)
      (h : G.IsTree) (hw : IsSigning G w),
      size X = n ∧ wiener h hw = M n ∧ HasShape w k := by
  obtain ⟨A,B,FA,FB,T,ha,hb,hs,hk',ht⟩ := code_witness hn hk
  have hpos : 0 < Fintype.card A := by unfold size at ha; omega
  have he : size (A ⊕ B) = n := by
    simpa only [size, Fintype.card_sum, Nat.cast_add] using hs
  refine ⟨A ⊕ B,inferInstance,T.graph,weight T.edge,T.graph_tree hpos,T.signing,he,?_,
    A,B,FA,FB,T,Equiv.refl _,ha,hb,hk',ht,fun _ _ => rfl⟩
  have hval := (model_minimum T ha hb).2.mpr ht
  rw [hs] at hval
  have hidx := index2_eq_twice (T.graph_tree hpos) T.signing
  rw [T.graph_score hpos,hval] at hidx
  omega

/-- Two winning signings have isomorphic underlying graphs exactly when
their smaller parts have the same size, regardless of the labels and signs. -/
theorem iso_iff_code {k l : ℤ} (hw : IsSigning G w) (hw' : IsSigning G' w')
    (hs : HasShape w k) (hs' : HasShape w' l) (hn : size V = size W) :
    Nonempty (G ≃g G') ↔ k = l := by
  obtain ⟨A,B,FA,FB,T,e,ha,hb,rfl,ht,hwt⟩ := hs
  obtain ⟨C,D,FC,FD,U,f,hc,hd,rfl,hu,hwu⟩ := hs'
  rw [← ht.iso_iff hu ha hb hc hd (by rw [parts e,parts f,hn])]
  constructor
  · rintro ⟨g⟩
    refine ⟨(e.trans g.toEquiv).trans f.symm, ?_⟩
    intro x y
    simp only [hwt,hwu,Equiv.trans_apply,Equiv.apply_symm_apply,← hw.adj_iff,← hw'.adj_iff]
    exact g.map_rel_iff.symm
  · rintro ⟨g,hg⟩
    refine ⟨⟨(e.symm.trans g).trans f,?_⟩⟩
    intro x y
    have hxy := hg (e.symm x) (e.symm y)
    simp only [hwt,hwu,e.apply_symm_apply,← hw.adj_iff,← hw'.adj_iff] at hxy
    exact hxy.symm

/-- Infinitely many orders admit two nonisomorphic minimizing trees. -/
theorem infinitely_many_ties (b : ℤ) :
    ∃ (n : ℤ) (X Y : Type) (_ : Fintype X) (_ : Fintype Y)
      (G : SimpleGraph X) (G' : SimpleGraph Y) (w : X → X → ℤ) (w' : Y → Y → ℤ)
      (h : G.IsTree) (h' : G'.IsTree) (hw : IsSigning G w) (hw' : IsSigning G' w'),
      b < n ∧ 30 ≤ n ∧ size X = n ∧ size Y = n ∧
      wiener h hw = M n ∧ wiener h' hw' = M n ∧ ¬ Nonempty (G ≃g G') := by
  obtain ⟨n,k,hb,hn,h₁,h₂⟩ := arbitrarily_large_ties b
  obtain ⟨X,FX,G,w,h,hw,hx,hs,ht⟩ :=
    attain_code (n:=n) (k:=k) (by omega) (.inr ⟨by omega,h₁⟩)
  obtain ⟨Y,FY,G',w',h',hw',hy,hs',ht'⟩ :=
    attain_code (n:=n) (k:=k+1) (by omega) (.inr ⟨by omega,h₂⟩)
  refine ⟨n,X,Y,FX,FY,G,G',w,w',h,h',hw,hw',hb,hn,hx,hy,hs,hs',?_⟩
  rw [iso_iff_code hw hw' ht ht' (hx.trans hy.symm)]
  omega
end
end Signed
