import DoubleOrientation

namespace Thomassen
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

def rigidityDeficit (d : ℕ) : ℕ := (d+1).choose 2

theorem twice_rigidityDeficit (d : ℕ) : 2 * rigidityDeficit d = d*(d+1) := by
  unfold rigidityDeficit
  rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm 2]
  have he : 2 ∣ (d+1)*d := by simpa using (Nat.even_mul_pred_self (d+1)).two_dvd
  rw [Nat.div_mul_cancel he]
  exact Nat.mul_comm _ _

theorem conn_mono (G : SimpleGraph V) {a b : ℕ} (hab : a ≤ b) (h : IsVertexKConnected G b) :
    IsVertexKConnected G a :=
  ⟨lt_of_le_of_lt hab h.1,fun S hS => h.2 S (lt_of_lt_of_le hS hab)⟩

/-- Exactly the two numerical consequences of a spanning minimally d-rigid graph. -/
def HasSparseRankSize (G : SimpleGraph V) [Fintype G.edgeSet] (d : ℕ) : Prop :=
  Fintype.card G.edgeSet + rigidityDeficit d = d*Fintype.card V ∧
  ∀ X : Finset V, d ≤ X.card → edgeCount G X + rigidityDeficit d ≤ d*X.card

/-- Two edge-disjoint spanning graphs satisfying the minimal-rigidity sparsity bound. -/
noncomputable def SparsePacking (G : SimpleGraph V) (d : ℕ) : Prop := by
  classical
  exact ∃ G₁ G₂ : SimpleGraph V,
    G₁ ≤ G ∧ G₂ ≤ G ∧ (∀ u v, G₁.Adj u v → ¬ G₂.Adj u v) ∧
    HasSparseRankSize G₁ d ∧ HasSparseRankSize G₂ d

/-- Conditional reduction from rigidity packing, not itself the packing theorem. -/
theorem orientation_of_sparse_packing (G : SimpleGraph V) (k d : ℕ) (hk : 1 ≤ k) (hd2 : 2 ≤ d)
    (hd : 4*k ≤ d+4) (hn : k < Fintype.card V)
    (hC : rigidityDeficit d ≤ Fintype.card V) (hp : SparsePacking G d) :
    ∃ A : V → V → Prop, IsOrientation G A ∧ IsVertexKStronglyConnected A k := by
  classical
  obtain ⟨G₁,G₂,h₁,h₂,hdis,hf₁, hf₂⟩ := hp
  obtain ⟨R,_,hR⟩ := Finset.exists_subset_card_eq (s := (univ : Finset V)) (by simpa using hC)
  exact double_sparse_orientation G G₁ G₂ h₁ h₂ hdis d k _ hk hd2 hd (twice_rigidityDeficit d)
    hn R hR hf₁.1 hf₂.1 hf₁.2 hf₂.2

/-- For k≥2 the numerical connectivity threshold from the 2025 paper fits inside 320 k². -/
theorem packing_threshold (k : ℕ) (hk : 2 ≤ k) :
    20*(4*k-4)*(4*k-4+1) ≤ 320*k^2 := by
  have h4 : 4*k-4 ≤ 4*k := by omega
  have h5 : 4*k-4+1 ≤ 4*k := by omega
  have hm := Nat.mul_le_mul h4 h5
  nlinarith

theorem deficit_le_threshold (k : ℕ) (hk : 2 ≤ k) :
    rigidityDeficit (4*k-4) ≤ 320*k^2 := by
  have h := twice_rigidityDeficit (4*k-4)
  have hb := packing_threshold k hk
  nlinarith

/-- Theorem 1.2, k≥2, explicitly conditional on the two-subgraph packing implication.
The hypothesis is a proof obligation, not an axiom and not a final theorem. -/
theorem thomassen_ge_two_of_packing (G : SimpleGraph V) (k : ℕ) (hk : 2 ≤ k)
    (hG : IsVertexKConnected G (320*k^2))
    (hpack : IsVertexKConnected G (20*(4*k-4)*(4*k-4+1)) → SparsePacking G (4*k-4)) :
    ∃ A : V → V → Prop, IsOrientation G A ∧ IsVertexKStronglyConnected A k := by
  have hkbound : k ≤ 320*k^2 := by nlinarith
  exact orientation_of_sparse_packing G k (4*k-4) (by omega) (by omega) (by omega)
    (hkbound.trans_lt hG.1) ((deficit_le_threshold k hk).trans hG.1.le)
    (hpack (conn_mono G (packing_threshold k hk) hG))

/-- A single packing implication suffices for all positive k, using d=2 at k=1.
This is not an unconditional proof of Theorem 1.2. -/
theorem thomassen_of_packing (G : SimpleGraph V) (k : ℕ) (hk : 0 < k)
    (hG : IsVertexKConnected G (320*k^2))
    (hpack : ∀ d : ℕ, 2 ≤ d → IsVertexKConnected G (20*d*(d+1)) → SparsePacking G d) :
    ∃ A : V → V → Prop, IsOrientation G A ∧ IsVertexKStronglyConnected A k := by
  by_cases h : 2 ≤ k
  · exact thomassen_ge_two_of_packing G k h hG (hpack (4*k-4) (by omega))
  · have hk1 : k = 1 := by omega
    subst k
    have hG' : IsVertexKConnected G 320 := by simpa using hG
    have hn : 1 < Fintype.card V := (by decide : 1 ≤ 320).trans_lt hG'.1
    have hC : rigidityDeficit 2 ≤ Fintype.card V := by
      have h3 : 3 ≤ Fintype.card V := (by decide : 3 ≤ 320).trans hG'.1.le
      simpa [rigidityDeficit] using h3
    have h120 : IsVertexKConnected G 120 := conn_mono G (by decide : 120 ≤ 320) hG'
    have hp := hpack 2 (by decide) (by simpa using h120)
    exact orientation_of_sparse_packing G 1 2 (by decide) (by decide) (by decide) hn hC hp

#print axioms thomassen_of_packing
#print axioms twice_rigidityDeficit
#print axioms conn_mono
#print axioms orientation_of_sparse_packing
#print axioms packing_threshold
#print axioms deficit_le_threshold
#print axioms thomassen_ge_two_of_packing
end Thomassen
