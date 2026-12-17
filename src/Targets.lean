import MainReduction

namespace Thomassen
variable {V : Type*} [Fintype V]

/-- Exact relation-based statement of Theorem 1.2, with no packing hypothesis. -/
def Theorem1_2 (G : SimpleGraph V) (k : ℕ) : Prop :=
  0 < k → IsVertexKConnected G (320*k^2) →
    ∃ A : V → V → Prop, IsOrientation G A ∧ IsVertexKStronglyConnected A k

/-- The remaining packing obligation suffices for the full target, with no restriction on k. -/
theorem target_of_packing (G : SimpleGraph V)
    (hp : ∀ d : ℕ, 2 ≤ d → IsVertexKConnected G (20*d*(d+1)) → SparsePacking G d)
    (k : ℕ) : Theorem1_2 G k := by
  classical
  intro hk hG
  exact thomassen_of_packing G k hk hG hp

#print axioms target_of_packing
end Thomassen
