import Orientation
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Thomassen
open Finset
variable {V : Type*} [Fintype V]

noncomputable def edgeCount (G : SimpleGraph V) [Fintype G.edgeSet] (X : Finset V) : ℕ :=
  (internalEdges (fun (e : G.edgeSet) v => v ∈ e.val) X).card

theorem edgeCount_le_choose (G : SimpleGraph V) [Fintype G.edgeSet] (X : Finset V) :
    edgeCount G X ≤ X.card.choose 2 := by
  classical
  have heq : (internalEdges (fun (e : G.edgeSet) v => v ∈ e.val) X).card =
      (G.edgeFinset.filter (fun e => e.toFinset ⊆ X)).card := by
    apply Finset.card_bij (fun e _ => e.val)
    · intro e he
      refine Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr e.property, ?_⟩
      intro v hv
      simp only [internalEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact he v (Sym2.mem_toFinset.mp hv)
    · intro a ha b hb hab
      exact Subtype.ext hab
    · intro e he
      refine ⟨⟨e,G.mem_edgeFinset.mp (Finset.mem_filter.mp he).1⟩, ?_, rfl⟩
      simp only [internalEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      intro v hv
      exact (Finset.mem_filter.mp he).2 (Sym2.mem_toFinset.mpr hv)
  rw [edgeCount, heq]
  calc
    _ = (G.induce (↑X : Set V)).edgeFinset.card := by
      convert G.card_filter_edgeFinset_toFinset_subset X using 1
      congr 1
      ext e; simp
    _ ≤ X.card.choose 2 := by
      simpa using (G.induce (↑X : Set V)).card_edgeFinset_le_card_choose_two

noncomputable def prescribed (d : ℕ) (R : Finset V) (v : V) : ℕ :=
  by classical exact if v ∈ R then d-1 else d

theorem sum_prescribed [DecidableEq V] (d : ℕ) (hd : 0 < d) (R X : Finset V) :
    (∑ v ∈ X, prescribed d R v) + (X ∩ R).card = d * X.card := by
  classical
  have hcard : (X ∩ R).card = ∑ v ∈ X, if v ∈ R then 1 else 0 := by
    rw [← Finset.card_filter]; congr 1
  rw [hcard, ← Finset.sum_add_distrib]
  have h : ∀ v : V, prescribed d R v + (if v ∈ R then 1 else 0) = d := by
    intro v; by_cases hv : v ∈ R <;> simp [prescribed,hv] <;> omega
  simp_rw [h]
  simp [Nat.mul_comm]

theorem choose_le_mul_pred (x d : ℕ) (h : x ≤ d) : x.choose 2 ≤ (d-1)*x := by
  rw [Nat.choose_two_right]
  have h' : x * (x-1) ≤ x * (d-1) := Nat.mul_le_mul_left _ (Nat.sub_le_sub_right h 1)
  exact (Nat.div_le_self _ _).trans (by simpa [Nat.mul_comm] using h')

/-- Abstract sparsity assumptions of a minimally d-rigid graph, isolated from rigidity. -/
theorem prescribed_orientation_of_sparse (G : SimpleGraph V) [Fintype G.edgeSet]
    (d C : ℕ) (hd : 0 < d) (R : Finset V) (hR : R.card = C)
    (hfull : Fintype.card G.edgeSet + C = d * Fintype.card V)
    (hsparse : ∀ X : Finset V, d ≤ X.card → edgeCount G X + C ≤ d * X.card) :
    ∃ A : V → V → Prop, IsOrientation G A ∧ ∀ v, indegree A v = prescribed d R v := by
  classical
  apply hakimi_orientation G (prescribed d R)
  · have hs := sum_prescribed d hd R (univ : Finset V)
    simp at hs
    rw [hR] at hs
    omega
  · intro X
    change edgeCount G X ≤ ∑ v ∈ X, prescribed d R v
    have hs := sum_prescribed d hd R X
    have hXR : (X ∩ R).card ≤ C := by rw [← hR]; exact Finset.card_le_card Finset.inter_subset_right
    by_cases hx : d ≤ X.card
    · have hh := hsparse X hx; omega
    · have hb := (edgeCount_le_choose G X).trans (choose_le_mul_pred X.card d (by omega))
      have hl : (d-1)*X.card ≤ ∑ v ∈ X, prescribed d R v := by
        rw [show (d-1)*X.card = ∑ _v ∈ X, (d-1) by simp [Nat.mul_comm]]
        apply Finset.sum_le_sum
        intro v hv; by_cases hr : v ∈ R <;> simp [prescribed,hr]
      exact hb.trans hl

#print axioms edgeCount_le_choose
#print axioms sum_prescribed
#print axioms choose_le_mul_pred
#print axioms prescribed_orientation_of_sparse
end Thomassen
