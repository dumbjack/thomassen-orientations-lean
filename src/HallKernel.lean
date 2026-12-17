import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Combinatorics.SimpleGraph.Finite

namespace Thomassen
open Finset

variable {E V : Type*} [Fintype E] [Fintype V]

noncomputable def internalEdges (inc : E → V → Prop) (X : Finset V) : Finset E :=
  by classical exact univ.filter (fun e => ∀ v, inc e v → v ∈ X)

def slots (g : V → ℕ) (X : Finset V) : Finset (Σ v, Fin (g v)) :=
  X.sigma (fun _ => univ)

omit [Fintype V] in
theorem card_slots (g : V → ℕ) (X : Finset V) :
    (slots g X).card = ∑ v ∈ X, g v := by
  simp [slots, Finset.card_sigma]

theorem slot_assignment_iff (inc : E → V → Prop) (g : V → ℕ) :
    (∃ f : E ≃ (Σ v, Fin (g v)), ∀ e, inc e (f e).1) ↔
    (Fintype.card E = ∑ v, g v) ∧
      (∀ X : Finset V, (internalEdges inc X).card ≤ ∑ v ∈ X, g v) := by
  classical
  constructor
  · rintro ⟨f, hf⟩
    constructor
    · simpa [Fintype.card_sigma] using Fintype.card_congr f
    · intro X
      rw [← card_slots]
      rw [← Finset.card_image_of_injective (internalEdges inc X) f.injective]
      apply Finset.card_le_card
      intro s hs
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
      have h : ∀ v, inc e v → v ∈ X := (Finset.mem_filter.mp he).2
      simp [slots, h _ (hf e)]
  · rintro ⟨hcard, hX⟩
    let r : E → (Σ v, Fin (g v)) → Prop := fun e s => inc e s.1
    have hHall : ∀ A : Finset E, A.card ≤ (univ.filter (fun s => ∃ e ∈ A, r e s)).card := by
      intro A
      let X : Finset V := univ.filter (fun v => ∃ e ∈ A, inc e v)
      have hsub : A ⊆ internalEdges inc X := by
        intro e he
        simp only [internalEdges, Finset.mem_filter, Finset.mem_univ, true_and]
        intro v hv
        simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨e, he, hv⟩
      have heq : univ.filter (fun s => ∃ e ∈ A, r e s) = slots g X := by
        ext s
        simp [slots, X, r]
      rw [heq, card_slots]
      exact (Finset.card_le_card hsub).trans (hX X)
    obtain ⟨f, hi, hf⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective r).mp hHall
    have hb : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hi, by simpa [Fintype.card_sigma] using hcard⟩
    exact ⟨Equiv.ofBijective f hb, hf⟩

noncomputable def headDegree (h : E → V) (v : V) : ℕ :=
  by classical exact (univ.filter (fun e => h e = v)).card

theorem head_assignment_iff (inc : E → V → Prop) (g : V → ℕ) :
    (∃ h : E → V, (∀ e, inc e (h e)) ∧ (∀ v, headDegree h v = g v)) ↔
    (Fintype.card E = ∑ v, g v) ∧
      (∀ X : Finset V, (internalEdges inc X).card ≤ ∑ v ∈ X, g v) := by
  classical
  rw [← slot_assignment_iff inc g]
  constructor
  · rintro ⟨h, hh, hd⟩
    let q (v : V) : {e // h e = v} ≃ Fin (g v) :=
      Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_fin]; exact hd v)
    let f := (Equiv.sigmaFiberEquiv h).symm.trans (Equiv.sigmaCongrRight q)
    refine ⟨f, ?_⟩
    intro e
    change inc e (h e)
    exact hh e
  · rintro ⟨f, hf⟩
    let h : E → V := fun e => (f e).1
    refine ⟨h, hf, ?_⟩
    intro v
    have heq : (univ.filter (fun e => h e = v)).image f = slots g {v} := by
      ext s
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        slots, Finset.mem_sigma, Finset.mem_singleton, and_true]
      constructor
      · rintro ⟨e, he, rfl⟩
        exact he
      · intro hs
        refine ⟨f.symm s, ?_, f.apply_symm_apply s⟩
        simpa [h] using hs
    calc
      headDegree h v = ((univ.filter (fun e => h e = v)).image f).card := by
        rw [Finset.card_image_of_injective _ f.injective]
        rfl
      _ = g v := by rw [heq, card_slots]; simp

/-- Hakimi's prescribed-indegree theorem in edge-head representation. -/
theorem hakimi (G : SimpleGraph V) (g : V → ℕ) [Fintype G.edgeSet] :
    (∃ h : G.edgeSet → V, (∀ e, h e ∈ e.1) ∧
      (∀ v, headDegree h v = g v)) ↔
    (Fintype.card G.edgeSet = ∑ v, g v) ∧
      (∀ X : Finset V,
        (internalEdges (fun (e : G.edgeSet) v => v ∈ e.1) X).card ≤ ∑ v ∈ X, g v) :=
  head_assignment_iff (fun (e : G.edgeSet) v => v ∈ e.1) g

#print axioms card_slots
#print axioms slot_assignment_iff
#print axioms head_assignment_iff
#print axioms hakimi
end Thomassen
