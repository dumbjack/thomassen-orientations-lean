import Sparse

namespace Thomassen
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def incomingPairs (A : V → V → Prop) (X Y : Finset V) : Finset (V × V) :=
  by classical exact (X ×ˢ Y).filter (fun p => A p.2 p.1)

theorem mem_incomingPairs (A : V → V → Prop) (X Y : Finset V) (p : V × V) :
    p ∈ incomingPairs A X Y ↔ p.1 ∈ X ∧ p.2 ∈ Y ∧ A p.2 p.1 := by
  classical
  simp [incomingPairs, and_assoc]

theorem card_incomingPairs (A : V → V → Prop) (X Y : Finset V) :
    (incomingPairs A X Y).card = ∑ v ∈ X, (@Finset.filter V (fun u => A u v) (Classical.decPred _) Y).card := by
  classical
  have heq : (incomingPairs A X Y).card = (X.sigma (fun v => Y.filter (fun u => A u v))).card := by
    apply Finset.card_bij (fun p _ => ⟨p.1,p.2⟩)
    · intro p hp
      have h := (mem_incomingPairs A X Y p).mp hp
      simpa using h
    · intro a ha b hb hab
      cases a; cases b; cases hab; rfl
    · intro p hp
      refine ⟨(p.1,p.2), ?_, ?_⟩
      · rw [mem_incomingPairs]; simpa using hp
      · cases p; rfl
  rw [heq, Finset.card_sigma]

theorem sum_indegree_eq_card (A : V → V → Prop) (X : Finset V) :
    (∑ v ∈ X, indegree A v) = (incomingPairs A X univ).card := by
  classical
  rw [card_incomingPairs]
  apply Finset.sum_congr rfl
  intro v hv
  unfold indegree
  congr 1

theorem orientation_not_reverse (G : SimpleGraph V) (A : V → V → Prop) (hA : IsOrientation G A)
    {u v : V} (h : A u v) : ¬ A v u := by
  rcases hA.2 u v (hA.1 u v h) with h' | h'
  · exact h'.2
  · exact False.elim (h'.2 h)

theorem card_pairs_le_edgeCount (G : SimpleGraph V) [Fintype G.edgeSet]
    (A : V → V → Prop) (hA : IsOrientation G A) (X Y Z : Finset V)
    (hX : X ⊆ Z) (hY : Y ⊆ Z) : (incomingPairs A X Y).card ≤ edgeCount G Z := by
  classical
  unfold edgeCount
  let f : ↥(incomingPairs A X Y) → ↥(internalEdges (fun (e : G.edgeSet) v => v ∈ e.val) Z) := fun p =>
    ⟨⟨s(p.val.2,p.val.1), (G.mem_edgeSet).mpr (hA.1 _ _ ((mem_incomingPairs A X Y p.val).mp p.property).2.2)⟩, by
      have h := (mem_incomingPairs A X Y p.val).mp p.property
      simp only [internalEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      intro v hv
      rcases Sym2.mem_iff.mp hv with hv | hv
      · exact hv.symm ▸ hY h.2.1
      · exact hv.symm ▸ hX h.1⟩
  apply Finset.card_le_card_of_injective (f := f)
  intro p q he
  have hs : s(p.val.2,p.val.1) = s(q.val.2,q.val.1) := congrArg (fun a => a.val.val) he
  rcases Sym2.eq_iff.mp hs with h | h
  · exact Subtype.ext (Prod.ext h.2 h.1)
  · have hp := ((mem_incomingPairs A X Y p.val).mp p.property).2.2
    have hq := ((mem_incomingPairs A X Y q.val).mp q.property).2.2
    have hrev : A p.val.1 p.val.2 := h.1.symm ▸ h.2.symm ▸ hq
    exact False.elim (orientation_not_reverse G A hA hp hrev)

noncomputable def externalIn (A : V → V → Prop) (X : Finset V) : Finset V :=
  by classical exact univ.filter (fun u => u ∉ X ∧ ∃ v ∈ X, A u v)

theorem mem_externalIn (A : V → V → Prop) (X : Finset V) (u : V) :
    u ∈ externalIn A X ↔ u ∉ X ∧ ∃ v ∈ X, A u v := by
  classical
  simp [externalIn]

theorem incoming_pairs_eq_union (A : V → V → Prop) (X : Finset V) :
    incomingPairs A X univ = incomingPairs A X (X ∪ externalIn A X) := by
  classical
  ext p
  simp only [mem_incomingPairs, mem_univ, true_and, mem_union, mem_externalIn]
  constructor
  · rintro ⟨hx, ha⟩
    refine ⟨hx, ?_, ha⟩
    by_cases h : p.2 ∈ X
    · exact Or.inl h
    · exact Or.inr ⟨h,p.1,hx,ha⟩
  · rintro ⟨hx,_,ha⟩; exact ⟨hx,ha⟩

theorem sum_indegree_le_union_edges (G : SimpleGraph V) [Fintype G.edgeSet]
    (A : V → V → Prop) (hA : IsOrientation G A) (X : Finset V) :
    (∑ v ∈ X, indegree A v) ≤ edgeCount G (X ∪ externalIn A X) := by
  rw [sum_indegree_eq_card, incoming_pairs_eq_union]
  exact card_pairs_le_edgeCount G A hA X _ _ Finset.subset_union_left subset_rfl

theorem sum_indegree_le_internal_plus_external (G : SimpleGraph V) [Fintype G.edgeSet]
    (A : V → V → Prop) (hA : IsOrientation G A) (X : Finset V) :
    (∑ v ∈ X, indegree A v) ≤ edgeCount G X + X.card * (externalIn A X).card := by
  classical
  rw [sum_indegree_eq_card]
  have he : incomingPairs A X univ = incomingPairs A X X ∪ incomingPairs A X (externalIn A X) := by
    rw [incoming_pairs_eq_union]
    ext p; simp only [mem_incomingPairs, mem_union]; tauto
  rw [he]
  apply (Finset.card_union_le _ _).trans
  apply Nat.add_le_add
  · exact card_pairs_le_edgeCount G A hA X X X subset_rfl subset_rfl
  · rw [← Finset.card_product]
    apply Finset.card_le_card
    intro p hp
    have h := (mem_incomingPairs A X (externalIn A X) p).mp hp
    exact Finset.mem_product.mpr ⟨h.1,h.2.1⟩

#print axioms sum_indegree_le_union_edges
#print axioms sum_indegree_le_internal_plus_external
end Thomassen
