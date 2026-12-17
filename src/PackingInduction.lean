import Elimination

namespace Thomassen
open Finset
universe u

/-- Abstract form of the vertex-elimination induction in the proof of Theorem 1.6.
The only hypotheses beyond connectivity are the base and lifting properties of P.
No existence of a suitable eliminable vertex is asserted here. -/
theorem packing_elimination_induction (k : ℕ)
    (P : (W : Type u) → [Fintype W] → SimpleGraph W → Prop)
    (base : ∀ (W : Type u) [Fintype W], Fintype.card W = k+1 → P W ⊤)
    (lift : ∀ (W : Type u) [Fintype W] [DecidableEq W] (G : SimpleGraph W),
      IsVertexKConnected G k → k+1 < Fintype.card W →
      ∃ z : W, P {v : W // v ≠ z} (fillDelete G z) → P W G) :
    ∀ (W : Type u) [Fintype W] [DecidableEq W] (G : SimpleGraph W), IsVertexKConnected G k → P W G := by
  classical
  have aux : ∀ n : ℕ, ∀ (W : Type u) [Fintype W] [DecidableEq W] (G : SimpleGraph W),
      Fintype.card W = n → IsVertexKConnected G k → P W G := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro W inst instD G hcard hG
      by_cases hn : Fintype.card W = k+1
      · rw [complete_of_connected_card G k hG hn]
        exact base W hn
      · have hh : k+1 < Fintype.card W := by have h := hG.1; omega
        obtain ⟨z,hz⟩ := lift W G hG hh
        apply hz
        have hsmall : Fintype.card {v : W // v ≠ z} < n := by
          rw [Fintype.card_subtype_compl (fun x : W => x = z)]
          simp; omega
        exact ih _ hsmall _ (fillDelete G z) rfl (fillDelete_connected G z k hG hh)
  intro W inst instD G hG
  exact aux _ W G rfl hG

#print axioms packing_elimination_induction
end Thomassen
