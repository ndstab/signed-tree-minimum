import Tree.BridgeModel
import Tree.Routes

/-!
# Every model is a standard graph tree

Build a walk by following predecessors. On any simple walk, the very first
step must move toward the target. Otherwise the predecessor of the second
vertex would be the first, which would then occur twice. The unique-predecessor
condition now gives uniqueness of simple paths.
-/
namespace Signed.Tree

open SimpleGraph SimpleGraph.Walk Sum

variable {A B : Type} [Fintype A] [Fintype B] (T : Tree A B)

/-- The graph supported by the model's nonzero entries. -/
def graph : SimpleGraph (A ⊕ B) where
  Adj u v := weight T.edge u v ≠ 0
  symm _ _ h := T.rev h
  loopless u := by cases u <;> simp [weight]

theorem signing : IsSigning T.graph (weight T.edge) where
  symm := T.ws
  off _ _ h := of_not_not h
  unit u v h := by
    change weight T.edge u v ≠ 0 at h
    cases u with
    | inl i =>
      cases v with
      | inl => exact (h rfl).elim
      | inr y => exact T.unit i y h
    | inr y =>
      cases v with
      | inl i => exact T.unit i y h
      | inr => exact (h rfl).elim

lemma connected_pair (x z : A ⊕ B) : T.graph.Reachable x z := by
  by_cases ne : x = z
  · subst z; exact ⟨.nil⟩
  obtain ⟨y, ⟨a, hy⟩, _⟩ := T.pred x z ne
  obtain ⟨p⟩ := connected_pair y z
  exact ⟨.cons a p⟩
termination_by T.len x z
decreasing_by omega

lemma path_data {x z : A ⊕ B} {p : T.graph.Walk x z} (hp : p.IsPath) :
    T.len x z = p.length ∧ T.val x z = walkSum (weight T.edge) p ∧
    ∀ y, T.Down x y z → y ∈ p.support := by
  induction p with
  | @nil u =>
    obtain ⟨hl, hv⟩ := T.diag u
    refine ⟨hl, ?_, ?_⟩
    · simp [hv, walkSum]
    · rintro y ⟨_, hy⟩
      omega
  | @cons u v z a p ih =>
    rw [cons_isPath_iff] at hp
    obtain ⟨hl, hv, hs⟩ := ih hp.1
    have down : T.Down u v z := by
      rcases T.step u v z a with h | h
      · exact ⟨a, h.1⟩
      · exact (hp.2 (hs u ⟨T.rev a, h.1⟩)).elim
    refine ⟨?_, ?_, ?_⟩
    · rw [down.2, hl, length_cons]
    · rw [T.dv down, hv, walkSum_cons]
    · intro y dy
      rw [T.down_unique dy down, support_cons]
      exact List.mem_cons_of_mem _ p.start_mem_support

lemma path_unique {x z : A ⊕ B} {p q : T.graph.Walk x z}
    (hp : p.IsPath) (hq : q.IsPath) : p = q := by
  induction p with
  | nil => exact ((isPath_iff_eq_nil q).mp hq).symm
  | @cons u v z a p ih =>
    cases q with
    | nil => exact (isPath_iff_eq_nil _).mp hp
    | @cons _ y _ b q =>
      have hp' := ((cons_isPath_iff _ _).mp hp).1
      have hq' := ((cons_isPath_iff _ _).mp hq).1
      have dp : T.Down u v z := ⟨a, by rw [(T.path_data hp).1, (T.path_data hp').1, length_cons]⟩
      have dq : T.Down u y z := ⟨b, by rw [(T.path_data hq).1, (T.path_data hq').1, length_cons]⟩
      have := T.down_unique dq dp
      subst y
      rw [ih hp' hq']

theorem graph_tree (ha : 0 < Fintype.card A) : T.graph.IsTree := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp ha
  haveI : Nonempty (A ⊕ B) := ⟨inl i⟩
  refine ⟨⟨T.connected_pair⟩, isAcyclic_of_path_unique ?_⟩
  intro u v p q
  exact Subtype.ext (T.path_unique p.property q.property)

theorem graph_score (ha : 0 < Fintype.card A) :
    index2 (T.graph_tree ha) (weight T.edge) = score2 T := by
  rw [score2_eq_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ =>
    congrArg (|·|) (T.path_data (route_isPath (T.graph_tree ha) x z)).2.1.symm

end Signed.Tree
