import Tree.Model
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Signed sums on mathlib trees

For a `SimpleGraph.IsTree`, choose the unique simple walk between each pair.
If two vertices are adjacent, exactly one of their walks to a fixed target
starts by visiting the other. We obtain both the length and signed sum
recurrences from this fact.
-/

namespace Signed

open SimpleGraph SimpleGraph.Walk

variable {V : Type} {G : SimpleGraph V} {w : V → V → ℤ}

/-- An undirected edge signing, represented by a matrix with zero off the graph. -/
structure IsSigning (G : SimpleGraph V) (w : V → V → ℤ) : Prop where
  symm : ∀ u v, w u v = w v u
  off : ∀ u v, ¬ G.Adj u v → w u v = 0
  unit : ∀ u v, G.Adj u v → w u v = 1 ∨ w u v = -1

lemma IsSigning.adj_iff (hw : IsSigning G w) (u v : V) :
    G.Adj u v ↔ w u v ≠ 0 := by
  constructor
  · intro h
    have := hw.unit u v h
    omega
  · intro h
    exact of_not_not fun he => h (hw.off _ _ he)

/-- Sum the signed weights in traversal order, before taking absolute value. -/
def walkSum (w : V → V → ℤ) {x y : V} (p : G.Walk x y) : ℤ :=
  (p.darts.map (fun d => w d.fst d.snd)).sum

lemma walkSum_cons {x y z : V} (a : G.Adj x y) (p : G.Walk y z) :
    walkSum w (.cons a p) = w x y + walkSum w p := by
  simp [walkSum]

lemma walkSum_reverse (hw : IsSigning G w) {x y : V} (p : G.Walk x y) :
    walkSum w p.reverse = walkSum w p := by
  have he : (fun d : G.Dart => w d.fst d.snd) ∘ Dart.symm =
      (fun d : G.Dart => w d.fst d.snd) := funext fun d => hw.symm d.snd d.fst
  unfold walkSum
  rw [darts_reverse, List.map_reverse, List.sum_reverse, List.map_map, he]

noncomputable section

/-- The unique simple walk in the original graph. -/
def route (h : G.IsTree) (x z : V) : G.Walk x z :=
  (h.existsUnique_path x z).exists.choose

lemma route_isPath (h : G.IsTree) (x z : V) : (route h x z).IsPath :=
  (h.existsUnique_path x z).exists.choose_spec

lemma route_eq (h : G.IsTree) {x z : V} {p : G.Walk x z} (hp : p.IsPath) :
    route h x z = p :=
  (h.existsUnique_path x z).unique (route_isPath h x z) hp

lemma route_rev (h : G.IsTree) (x z : V) : route h x z = (route h z x).reverse :=
  route_eq h (route_isPath h z x).reverse

lemma route_self (h : G.IsTree) (x : V) : route h x x = .nil :=
  route_eq h IsPath.nil

/-- Exactly one of the two paths starts by crossing the given edge. -/
lemma route_step (h : G.IsTree) {x y : V} (a : G.Adj x y) (z : V) :
    route h x z = .cons a (route h y z) ∨ route h y z = .cons a.symm (route h x z) := by
  classical
  by_cases hy : y ∈ (route h x z).support
  · left
    have h₁ : (route h x z).takeUntil y hy = .cons a .nil :=
      (h.existsUnique_path x y).unique ((route_isPath h x z).takeUntil hy)
        (IsPath.nil.cons (by simpa using a.ne))
    have h₂ : (route h x z).dropUntil y hy = route h y z :=
      (route_eq h ((route_isPath h x z).dropUntil hy)).symm
    have ht := (route h x z).take_spec hy
    rw [h₁, h₂] at ht
    exact ht.symm
  · exact Or.inr (route_eq h ((route_isPath h x z).cons hy))

lemma route_len_step (h : G.IsTree) {x y : V} (a : G.Adj x y) (z : V) :
    (route h x z).length = (route h y z).length + 1 ∨
    (route h y z).length = (route h x z).length + 1 := by
  rcases route_step h a z with he | he
  · left; rw [he, length_cons]
  · right; rw [he, length_cons]

lemma route_pred (h : G.IsTree) {x z : V} (ne : x ≠ z) :
    ∃! y, G.Adj x y ∧ (route h x z).length = (route h y z).length + 1 := by
  have hex : ∃ (y : V) (a : G.Adj x y) (p : G.Walk y z), route h x z = .cons a p := by
    generalize route h x z = p
    cases p with
    | nil => exact (ne rfl).elim
    | cons a p => exact ⟨_, a, p, rfl⟩
  obtain ⟨y, a, p, he⟩ := hex
  have hp := route_isPath h x z
  rw [he, cons_isPath_iff] at hp
  have ey := route_eq h hp.1
  refine ⟨y, ⟨a, by rw [he, ey, length_cons]⟩, ?_⟩
  rintro v ⟨av, hv⟩
  rcases route_step h av z with h' | h'
  · exact (Walk.cons.inj (h'.symm.trans he)).1
  · rw [h', length_cons] at hv
    omega

/-- Double the Wiener index, written as an ordered sum on graph vertices. -/
def index2 [Fintype V] (h : G.IsTree) (w : V → V → ℤ) : ℤ :=
  ∑ x : V, ∑ z : V, |walkSum w (route h x z)|

end

end Signed
