import HallKernel
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace Thomassen
open Finset
variable {V : Type*} [Fintype V]

/-- Relation-based orientation; each edge has exactly one direction. -/
def IsOrientation (G : SimpleGraph V) (A : V → V → Prop) : Prop :=
  (∀ u v, A u v → G.Adj u v) ∧
  (∀ u v, G.Adj u v → (A u v ∧ ¬ A v u) ∨ (A v u ∧ ¬ A u v))

/-- Deleting fewer than k vertices leaves a strongly connected induced digraph. -/
def IsVertexKStronglyConnected (A : V → V → Prop) (k : ℕ) : Prop :=
  k < Fintype.card V ∧ ∀ S : Finset V, S.card < k →
    ∀ u v : {x : V // x ∉ S}, Relation.ReflTransGen (fun x y : {x : V // x ∉ S} => A x y) u v

def IsVertexKConnected (G : SimpleGraph V) (k : ℕ) : Prop :=
  IsVertexKStronglyConnected G.Adj k

/-- The arc relation of an edge-head assignment. -/
def headArc (G : SimpleGraph V) (h : G.edgeSet → V) (u v : V) : Prop :=
  ∃ e : G.edgeSet, e.val = s(u, v) ∧ h e = v

omit [Fintype V] in
theorem headArc_orientation (G : SimpleGraph V) (h : G.edgeSet → V)
    (hh : ∀ e, h e ∈ e.val) : IsOrientation G (headArc G h) := by
  constructor
  · rintro u v ⟨e, he, _⟩
    exact (G.mem_edgeSet).mp (he ▸ e.property)
  · intro u v huv
    let e : G.edgeSet := ⟨s(u,v), (G.mem_edgeSet).mpr huv⟩
    have hmem := hh e
    change h e ∈ s(u,v) at hmem
    rcases Sym2.mem_iff.mp hmem with h1 | h2
    · right
      refine ⟨⟨e, Sym2.eq_swap, h1⟩, ?_⟩
      rintro ⟨f,hf,hv⟩
      have hfe : f = e := Subtype.ext hf
      exact huv.ne (h1.symm.trans (hfe ▸ hv))
    · left
      refine ⟨⟨e,rfl,h2⟩, ?_⟩
      rintro ⟨f,hf,hu⟩
      have hfe : f = e := Subtype.ext (hf.trans Sym2.eq_swap)
      exact huv.ne ((hfe ▸ hu).symm.trans h2)

noncomputable def indegree (A : V → V → Prop) (v : V) : ℕ :=
  by classical exact (univ.filter (fun u => A u v)).card

theorem indegree_headArc (G : SimpleGraph V) [Fintype G.edgeSet] (h : G.edgeSet → V)
    (hh : ∀ e, h e ∈ e.val) (v : V) : indegree (headArc G h) v = headDegree h v := by
  classical
  unfold indegree headDegree
  apply Finset.card_bij (fun u hu => ⟨s(u,v), (G.mem_edgeSet).mpr
    ((headArc_orientation G h hh).1 u v (Finset.mem_filter.mp hu).2)⟩)
  · intro u hu
    obtain ⟨e, he, hv⟩ := (Finset.mem_filter.mp hu).2
    have heq : e = ⟨s(u,v), (G.mem_edgeSet).mpr
      ((headArc_orientation G h hh).1 u v (Finset.mem_filter.mp hu).2)⟩ := Subtype.ext he
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact heq ▸ hv
  · intro a ha b hb hab
    have h := congrArg Subtype.val hab
    rcases Sym2.eq_iff.mp h with h | h
    · exact h.1
    · exact h.1.trans h.2
  · intro e he
    have hv := (Finset.mem_filter.mp he).2
    have hmem : v ∈ e.val := hv ▸ hh e
    have hex : ∃ a b : V, e.val = s(a,b) := Sym2.inductionOn e.val (fun a b => ⟨a,b,rfl⟩)
    obtain ⟨a,b,hab⟩ := hex
    have hm : v ∈ s(a,b) := hab ▸ hmem
    rcases Sym2.mem_iff.mp hm with ha | hb
    · subst a
      have hArc : headArc G h b v := ⟨e,hab.trans Sym2.eq_swap,hv⟩
      refine ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hArc⟩,?_⟩
      exact Subtype.ext (hab.trans Sym2.eq_swap).symm
    · subst b
      have hArc : headArc G h a v := ⟨e,hab,hv⟩
      refine ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hArc⟩,?_⟩
      exact Subtype.ext hab.symm

/-- Hakimi sufficiency in a relation-based digraph interface. -/
theorem hakimi_orientation (G : SimpleGraph V) [Fintype G.edgeSet] (g : V → ℕ)
    (hcard : Fintype.card G.edgeSet = ∑ v, g v)
    (hX : ∀ X : Finset V, (internalEdges (fun (e : G.edgeSet) v => v ∈ e.1) X).card ≤ ∑ v ∈ X, g v) :
    ∃ A : V → V → Prop, IsOrientation G A ∧ ∀ v, indegree A v = g v := by
  obtain ⟨h,hh,hd⟩ := (hakimi G g).mpr ⟨hcard,hX⟩
  exact ⟨headArc G h,headArc_orientation G h hh,fun v => (indegree_headArc G h hh v).trans (hd v)⟩

#print axioms headArc_orientation
#print axioms indegree_headArc
#print axioms hakimi_orientation
end Thomassen
