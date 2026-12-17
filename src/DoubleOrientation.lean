import InNeighbor

namespace Thomassen
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem half_of_disjoint (R X Y : Finset V) (h : Disjoint X Y) :
    2*(X∩R).card ≤ R.card ∨ 2*(Y∩R).card ≤ R.card := by
  have hd : Disjoint (X∩R) (Y∩R) := Finset.disjoint_left.mpr (fun a ha hb => Finset.disjoint_left.mp h (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hb).1)
  have hsub : (X∩R) ∪ (Y∩R) ⊆ R := Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd] at hc
  omega

/-- Pure directed cut argument, independent of the rigidity packing theorem. -/
theorem strong_of_two_expanders (A B D : V → V → Prop) (k : ℕ) (hn : k < Fintype.card V)
    (R : Finset V)
    (ha : ∀ X : Finset V, X.Nonempty → 2*(X∩R).card ≤ R.card → k ≤ (externalIn A X).card)
    (hb : ∀ X : Finset V, X.Nonempty → 2*(X∩R).card ≤ R.card → k ≤ (externalIn B X).card)
    (hDA : ∀ u v, A u v → D u v) (hDB : ∀ u v, B u v → D v u) :
    IsVertexKStronglyConnected D k := by
  classical
  refine ⟨hn, ?_⟩
  intro S hS u v
  by_contra hreach
  let Y : Finset V := univ.filter (fun a => ∃ ha : a ∉ S,
    Relation.ReflTransGen (fun x y : {x : V // x ∉ S} => D x y) u ⟨a,ha⟩)
  let X : Finset V := (univ \ S) \ Y
  have hY : ∀ a : V, a ∈ Y ↔ ∃ ha : a ∉ S,
    Relation.ReflTransGen (fun x y : {x : V // x ∉ S} => D x y) u ⟨a,ha⟩ := by
    intro a; simp [Y]
  have hX : ∀ a : V, a ∈ X ↔ a ∉ S ∧ a ∉ Y := by
    intro a; simp [X]
  have hy : Y.Nonempty := ⟨u.val,(hY _).mpr ⟨u.property,Relation.ReflTransGen.refl⟩⟩
  have hx : X.Nonempty := ⟨v.val,(hX _).mpr ⟨v.property,by
    intro hv
    obtain ⟨hnv,hr⟩ := (hY _).mp hv
    exact hreach hr⟩⟩
  have hd : Disjoint X Y := Finset.disjoint_left.mpr (fun a ha hya => (hX a).mp ha |>.2 hya)
  have hcut : ∀ a ∈ Y, ∀ b ∈ X, ¬ D a b := by
    intro a ha b hb hab
    obtain ⟨has,hr⟩ := (hY a).mp ha
    have hbs := (hX b).mp hb
    exact hbs.2 ((hY b).mpr ⟨hbs.1,Relation.ReflTransGen.tail hr hab⟩)
  rcases half_of_disjoint R X Y hd with h | h
  · have hbound := ha X hx h
    have hsub : externalIn A X ⊆ S := by
      intro a hmem
      obtain ⟨hna,b,hbx,hab⟩ := (mem_externalIn A X a).mp hmem
      by_contra has
      have hay : a ∈ Y := by
        by_contra hny
        exact hna ((hX a).mpr ⟨has,hny⟩)
      exact hcut a hay b hbx (hDA a b hab)
    exact (not_le_of_gt hS) (hbound.trans (Finset.card_le_card hsub))
  · have hbound := hb Y hy h
    have hsub : externalIn B Y ⊆ S := by
      intro a hmem
      obtain ⟨hna,b,hby,hab⟩ := (mem_externalIn B Y a).mp hmem
      by_contra has
      exact hcut b hby a ((hX a).mpr ⟨has,hna⟩) (hDB a b hab)
    exact (not_le_of_gt hS) (hbound.trans (Finset.card_le_card hsub))

/-- Merge orientations on edge-disjoint subgraphs, reversing the second one, and orient all leftover edges. -/
theorem merge_orientations (G G₁ G₂ : SimpleGraph V) (h₁ : G₁ ≤ G) (h₂ : G₂ ≤ G)
    (hdis : ∀ u v, G₁.Adj u v → ¬ G₂.Adj u v)
    (A B : V → V → Prop) (ha : IsOrientation G₁ A) (hb : IsOrientation G₂ B) :
    ∃ D : V → V → Prop, IsOrientation G D ∧ (∀ u v, A u v → D u v) ∧ (∀ u v, B u v → D v u) := by
  classical
  let e := Fintype.equivFin V
  let D : V → V → Prop := fun u v => A u v ∨ B v u ∨
    (G.Adj u v ∧ ¬G₁.Adj u v ∧ ¬G₂.Adj u v ∧ e u < e v)
  refine ⟨D, ⟨?_,?_⟩, fun u v h => Or.inl h, fun u v h => Or.inr (Or.inl h)⟩
  · intro u v h
    rcases h with h | h | h
    · exact h₁ (ha.1 _ _ h)
    · exact (h₂ (hb.1 _ _ h)).symm
    · exact h.1
  · intro u v huv
    have h1sym : G₁.Adj v u ↔ G₁.Adj u v := ⟨fun h => h.symm,fun h => h.symm⟩
    have h2sym : G₂.Adj v u ↔ G₂.Adj u v := ⟨fun h => h.symm,fun h => h.symm⟩
    by_cases h1 : G₁.Adj u v
    · have hn2 := hdis _ _ h1
      have hnv : ¬ B u v := fun h => hn2 (hb.1 _ _ h)
      have hnu : ¬ B v u := fun h => hn2 (hb.1 _ _ h).symm
      simpa [D,h1,h1sym,hn2,hnu,hnv] using ha.2 u v h1
    · by_cases h2 : G₂.Adj u v
      · have hnv : ¬ A u v := fun h => h1 (ha.1 _ _ h)
        have hnu : ¬ A v u := fun h => h1 (ha.1 _ _ h).symm
        rcases hb.2 u v h2 with h | h
        · right; simp [D,h1sym,h2sym,h2,hnv,hnu,h.1,h.2]
        · left; simp [D,h1sym,h2sym,h2,hnv,hnu,h.1,h.2]
      · have hna : ¬ A u v := fun h => h1 (ha.1 _ _ h)
        have hna' : ¬ A v u := fun h => h1 (ha.1 _ _ h).symm
        have hnb : ¬ B u v := fun h => h2 (hb.1 _ _ h)
        have hnb' : ¬ B v u := fun h => h2 (hb.1 _ _ h).symm
        have hne : e u ≠ e v := fun h => huv.ne (e.injective h)
        rcases lt_or_gt_of_ne hne with h | h
        · left; simp [D,h1,h2,h1sym,h2sym,hna,hna',hnb,hnb',huv,huv.symm,h,not_lt_of_gt h]
        · right; simp [D,h1,h2,h1sym,h2sym,hna,hna',hnb,hnb',huv,huv.symm,h,not_lt_of_gt h]

/-- The §4 orientation argument with the exact sparsity consequences of minimal rigidity. -/
theorem double_sparse_orientation (G G₁ G₂ : SimpleGraph V) [Fintype G₁.edgeSet] [Fintype G₂.edgeSet]
    (h₁ : G₁ ≤ G) (h₂ : G₂ ≤ G) (hdis : ∀ u v, G₁.Adj u v → ¬ G₂.Adj u v)
    (d k C : ℕ) (hk : 1 ≤ k) (hd2 : 2 ≤ d) (hd : 4*k ≤ d+4) (hc : 2*C = d*(d+1))
    (hn : k < Fintype.card V) (R : Finset V) (hR : R.card = C)
    (hf₁ : Fintype.card G₁.edgeSet+C = d*Fintype.card V)
    (hf₂ : Fintype.card G₂.edgeSet+C = d*Fintype.card V)
    (hs₁ : ∀ X : Finset V, d ≤ X.card → edgeCount G₁ X+C ≤ d*X.card)
    (hs₂ : ∀ X : Finset V, d ≤ X.card → edgeCount G₂ X+C ≤ d*X.card) :
    ∃ D : V → V → Prop, IsOrientation G D ∧ IsVertexKStronglyConnected D k := by
  have hd0 : 0 < d := by omega
  obtain ⟨A,ha,hda⟩ := prescribed_orientation_of_sparse G₁ d C hd0 R hR hf₁ hs₁
  obtain ⟨B,hb,hdb⟩ := prescribed_orientation_of_sparse G₂ d C hd0 R hR hf₂ hs₂
  obtain ⟨D,hD,hDA,hDB⟩ := merge_orientations G G₁ G₂ h₁ h₂ hdis A B ha hb
  exact ⟨D,hD,strong_of_two_expanders A B D k hn R
    (externalIn_ge_of_sparse G₁ d k C hk hd2 hd hc R hR hs₁ A ha hda)
    (externalIn_ge_of_sparse G₂ d k C hk hd2 hd hc R hR hs₂ B hb hdb) hDA hDB⟩

#print axioms half_of_disjoint
#print axioms strong_of_two_expanders
#print axioms merge_orientations
#print axioms double_sparse_orientation
end Thomassen
