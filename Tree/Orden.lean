import Tree.Theorem

/-!
A direct statement of T. S. Orden, Section 6, Question 2 (aiXiv:2612.05118v1).

Only ordinary graphs, edge signs and simple paths enter the optimization.
The candidate list uses only unsigned adjacency, counts and arithmetic.
The statements to inspect first are Wstar_spec, minimum, and question2.
-/
namespace Orden
open SimpleGraph Signed Sum
open scoped Classical
noncomputable section
variable {V : Type} {G : SimpleGraph V}

/-- One bit for each undirected edge. True means +1, false means -1. -/
abbrev Signing (G : SimpleGraph V) := G.edgeSet → Bool

/-- Zero extension is irrelevant on the edges of a walk in G. -/
def sign (σ : Signing G) (e : Sym2 V) : ℤ :=
  if h : e ∈ G.edgeSet then (if σ ⟨e,h⟩ then 1 else -1) else 0

def matrix (σ : Signing G) (x y : V) := sign σ s(x,y)

theorem legal (σ : Signing G) : IsSigning G (matrix σ) where
  symm x y := by unfold matrix; rw [Sym2.eq_swap]
  off x y h := by simp [matrix, sign, h]
  unit x y h := by
    unfold matrix sign
    rw [dif_pos (G.mem_edgeSet.mpr h)]
    split <;> simp

/-- Every legal matrix comes from an assignment on the edge set. -/
theorem encode {w : V → V → ℤ} (hw : IsSigning G w) :
    ∃ σ : Signing G, matrix σ = w := by
  let f : Sym2 V → ℤ := Sym2.lift ⟨w, hw.symm⟩
  let σ : Signing G := fun e => decide (f e.val = 1)
  refine ⟨σ, ?_⟩
  funext x y
  by_cases a : G.Adj x y
  · unfold matrix sign
    rw [dif_pos (G.mem_edgeSet.mpr a)]
    change (if decide (w x y = 1) then (1:ℤ) else -1) = w x y
    rcases hw.unit x y a with h|h <;> simp [h]
  · exact ((legal σ).off x y a).trans (hw.off x y a).symm

/-- Sum over the undirected edges of a walk. -/
def total (σ : Signing G) {x y : V} (p : G.Walk x y) : ℤ :=
  (p.edges.map (sign σ)).sum

lemma total_eq (σ : Signing G) {x y : V} (p : G.Walk x y) :
    total σ p = walkSum (matrix σ) p := by
  unfold total Walk.edges walkSum
  rw [List.map_map]
  rfl

/-- The order of the endpoints makes no difference. -/
def distance (h : G.IsTree) (σ : Signing G) : Sym2 V → ℤ :=
  Sym2.lift ⟨fun x y => |total σ (route h x y)|, by
    intro x y
    dsimp only
    rw [total_eq, total_eq, route_rev h x y, walkSum_reverse (legal σ)]⟩

theorem on_any_path (h : G.IsTree) (σ : Signing G) {x y : V} (p : G.Walk x y)
    (hp : p.IsPath) : distance h σ s(x,y) = |(p.edges.map (sign σ)).sum| := by
  change |total σ (route h x y)| = |total σ p|
  rw [route_eq h hp]

variable [Fintype V]

def W (h : G.IsTree) (σ : Signing G) : ℤ :=
  ∑ e : Sym2 V with ¬ e.IsDiag, distance h σ e

theorem W_eq (h : G.IsTree) (σ : Signing G) : W h σ = wiener h (legal σ) := by
  apply Finset.sum_congr rfl
  intro e _
  induction e using Sym2.ind with
  | _ x y =>
    change |total σ (route h x y)| = |walkSum (matrix σ) (route h x y)|
    rw [total_eq]

private theorem best (h : G.IsTree) : ∃ σ : Signing G, ∀ τ, W h σ ≤ W h τ := by
  obtain ⟨σ, _, hs⟩ := Finset.exists_min_image Finset.univ (W h)
    ⟨fun _ => true, Finset.mem_univ _⟩
  exact ⟨σ, fun τ => hs τ (Finset.mem_univ _)⟩

/-- First minimize over all signings of this fixed tree. -/
def Wstar (h : G.IsTree) := W h (best h).choose

theorem Wstar_spec (h : G.IsTree) : IsLeast (Set.range (W h)) (Wstar h) :=
  ⟨⟨(best h).choose, rfl⟩, by rintro m ⟨τ,rfl⟩; exact (best h).choose_spec τ⟩

theorem le_matrix (h : G.IsTree) {w : V → V → ℤ} (hw : IsSigning G w) :
    Wstar h ≤ wiener h hw := by
  obtain ⟨σ,rfl⟩ := encode hw
  rw [← W_eq]
  exact (Wstar_spec h).2 ⟨σ,rfl⟩

theorem lb (h : G.IsTree) (hn : 2 ≤ Fintype.card V) : M (size V) ≤ Wstar h := by
  unfold Wstar
  rw [W_eq]
  exact lower_bound h _ hn

/-- All per-tree minima at a given order. -/
def values (n : ℤ) : Set ℤ :=
  {m | ∃ (X : Type) (_ : Fintype X) (T : SimpleGraph X) (t : T.IsTree),
       (Fintype.card X : ℤ) = n ∧ Wstar t = m}

theorem minimum {n : ℤ} (hn : 2 ≤ n) : IsLeast (values n) (M n) := by
  constructor
  · obtain ⟨X,FX,T,w,t,hw,hc,he⟩ := (exact_minimum hn).1
    refine ⟨X,FX,T,t,hc,le_antisymm ((le_matrix t hw).trans_eq he) ?_⟩
    rw [← hc]
    exact lb t (by omega)
  · rintro _ ⟨X,FX,T,t,rfl,rfl⟩
    exact lb t (by omega)

/-- The two possible branch counts, with ties at the cutoff and at odd squares. -/
def permitted (n k : ℤ) : Prop :=
  let r : ℤ := Nat.sqrt n.toNat
  let d := n - r^2
  let c : ℤ := if r % 2 = 0 then 3 else 2
  (k = r ∧ d ≤ c) ∨ (k = r+1 ∧ (c ≤ d ∨ (d = 0 ∧ r % 2 = 1)))

theorem permitted_iff (n k : ℤ) : permitted n k ↔ Wins n k := by
  change ((k = root n ∧ n - root n ^ 2 ≤ (if root n % 2 = 0 then 3 else 2)) ∨
    (k = root n + 1 ∧ ((if root n % 2 = 0 then 3 else 2) ≤ n - root n ^ 2 ∨
      (n - root n ^ 2 = 0 ∧ root n % 2 = 1)))) ↔ Wins n k
  unfold Wins cut
  split <;> omega

/-- Left vertices are branches. On the right, none is the center and
some (i,j) is leaf j on branch i. These are all the edges, in either order. -/
def linked {A : Type} (t : A → ℕ) :
    (A ⊕ Option (Σ i, Fin (t i))) → (A ⊕ Option (Σ i, Fin (t i))) → Prop
  | inl _, inr none | inr none, inl _ => True
  | inl i, inr (some p) | inr (some p), inl i => i = p.1
  | _, _ => False

/-- An unsigned, purely structural list. There is no signing, cost,
distance, or optimization predicate on this side of the theorem. -/
def Listed (G : SimpleGraph V) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (t : A → ℕ)
    (e : (A ⊕ Option (Σ i, Fin (t i))) ≃ V),
    let n : ℤ := Fintype.card V
    let k : ℤ := Fintype.card A
    permitted n k ∧
    (∑ i, (t i : ℤ)) = n - k - 1 ∧
    (∀ i, (t i : ℤ) = (n-k-1)/k ∨ (t i : ℤ) = (n-k-1)/k + 1) ∧
    (∀ x y, G.Adj (e x) (e y) ↔ linked t x y)

open TwoLevel

private theorem support {A : Type} [DecidableEq A] (t : A → ℕ)
    {c : A → ℤ} (hc : ∀ i, c i = 1 ∨ c i = -1) (x y : Vertex t) :
    weight (edge c) x y ≠ 0 ↔ linked t x y := by
  have hn (i : A) : c i ≠ 0 := by specialize hc i; omega
  rcases x with i|(_|p) <;> rcases y with j|(_|q) <;>
    simp [weight,edge,linked,hn]

private theorem unsigned {w : V → V → ℤ} (hw : IsSigning G w)
    (hn : 31 ≤ size V) {k : ℤ} (hs : HasShape w k) : Listed G := by
  obtain ⟨A,B,FA,FB,T,e,_,_,_,ht,hwt⟩ := hs
  have hp := parts e
  rcases ht with ⟨h,_⟩|⟨_,hk,h⟩
  · omega
  obtain ⟨t,c,f,ht,hc,hf⟩ := h.presentation
  let g := Equiv.sumCongr (Equiv.refl A) f
  refine ⟨A,FA,t,g.trans e,?_,?_,?_,?_⟩
  · apply (permitted_iff _ _).mpr
    change Wins (size V) (size A)
    rw [← hp]; exact hk
  · change (∑ i, (t i : ℤ)) = size V - size A - 1
    rw [← hp, add_sub_cancel_left]; exact ht.1
  · change ∀ i, (t i : ℤ) = (size V - size A - 1)/size A ∨
      (t i : ℤ) = (size V - size A - 1)/size A + 1
    rw [← hp, add_sub_cancel_left]; exact ht.2
  · intro x y
    have hg : weight (edge c) x y = weight T.edge (g x) (g y) := by
      cases x <;> cases y <;> simp [g, weight, hf]
    rw [hw.adj_iff,Equiv.trans_apply,Equiv.trans_apply,← hwt,← hg]
    exact support t hc.1 x y

private theorem optimal_signs (h : G.IsTree) (hn : 31 ≤ size V) (hg : Listed G) :
    Wstar h = M (size V) := by
  obtain ⟨A,FA,t,e,hk,hs,ht,he⟩ := hg
  have hw : Wins (size V) (size A) := (permitted_iff _ _).mp hk
  obtain ⟨ha,hb,hf⟩ := (wins_iff (by omega : 29 ≤ size V)).mp hw
  have hl : BalancedLeaves t (size V - size A - 1) := ⟨hs,ht⟩
  obtain ⟨c,hc⟩ := exists_signs A
  let T := tree t c hc.1
  have hp : size A + size (Other t) = size V := parts e
  have hab : size A ≤ size (Other t) := by omega
  have htwin : Winner T := by
    apply (model_minimum T ha hab).2.mp
    rw [hp]
    change score2 (tree t c hc.1) = _
    rw [TwoLevel.score hc hl, show size A + (size V - size A - 1 + 1) = size V by omega]
    exact congrArg (fun z : ℤ => 2 * z) hf
  let w := fun u v => weight T.edge (e.symm u) (e.symm v)
  have adj (x y : V) : G.Adj x y ↔ w x y ≠ 0 := by
    have hh := he (e.symm x) (e.symm y)
    rw [e.apply_symm_apply,e.apply_symm_apply] at hh
    exact hh.trans (support t hc.1 _ _).symm
  have hw' : IsSigning G w :=
    ⟨fun _ _ => T.signing.symm _ _,
     fun x y a => of_not_not fun ha => a ((adj x y).mpr ha),
     fun x y a => T.signing.unit _ _ ((adj x y).mp a)⟩
  have hshape : HasShape w (size A) := by
    refine ⟨A,Other t,FA,inferInstance,T,e,ha,hab,rfl,htwin,?_⟩
    intro x y
    simp only [w, e.symm_apply_apply]
  have h2 : 2 ≤ Fintype.card V := by unfold size at hn; omega
  exact le_antisymm ((le_matrix h hw').trans_eq
    ((equality_iff h hw' h2).mpr ⟨_,hshape⟩)) (lb h h2)

theorem attains_iff (h : G.IsTree) (hn : 31 ≤ Fintype.card V) :
    Wstar h = M (size V) ↔ Listed G := by
  have hn' : 31 ≤ size V := by unfold size; omega
  refine ⟨fun he => ?_, optimal_signs h hn'⟩
  unfold Wstar at he
  rw [W_eq] at he
  obtain ⟨_,hs⟩ := (equality_iff h _ (by omega)).mp he
  exact unsigned (legal (best h).choose) hn' hs

/-- Orden, Section 6, Question 2. Compare the minimum of the fixed tree
against the minimum of every other tree of the same order. -/
theorem question2 (h : G.IsTree) (hn : 31 ≤ Fintype.card V) :
    (∀ (X : Type) (_ : Fintype X) (T : SimpleGraph X) (t : T.IsTree),
       Fintype.card X = Fintype.card V → Wstar h ≤ Wstar t) ↔ Listed G := by
  have h2 : 2 ≤ size V := by unfold size; omega
  rw [← attains_iff h hn]
  constructor
  · intro hh
    obtain ⟨X,FX,T,t,hcard,he⟩ := (minimum h2).1
    rw [← he]
    exact le_antisymm (hh X FX T t (by unfold size at hcard; omega))
      (he.trans_le (lb h (by omega)))
  · intro he X FX T t hc
    rw [he]
    exact (minimum h2).2 ⟨X,FX,T,t,by unfold size; omega,rfl⟩

end
end Orden
