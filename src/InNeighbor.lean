import Counting

namespace Thomassen
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Arithmetic core of the large-set case in Lemma 4.3. -/
theorem large_case (d k C r w : ℕ) (hk : 1 ≤ k) (hd2 : 2 ≤ d) (hd : 4*k ≤ d+4)
    (hc : 2*C = d*(d+1)) (hr : 2*r ≤ C) (hw : C ≤ d*w+r) : k ≤ w := by
  by_contra! h
  have hd0 : 0 < d := by omega
  have h4 : 4*w ≤ d := by omega
  have hm := Nat.mul_le_mul_left d h4
  nlinarith

/-- Arithmetic core of the small-set case in Lemma 4.3. -/
theorem small_case (d k x w : ℕ) (hk : 1 ≤ k) (hd2 : 2 ≤ d) (hd : 4*k ≤ d+4)
    (hx : 0 < x) (hxd : x < d) (he : (d-1)*x ≤ x.choose 2 + x*w) : k ≤ w := by
  by_contra! h
  have hd0 : 0 < d := by omega
  have hc : 2 * x.choose 2 ≤ x*(x-1) := by
    rw [Nat.choose_two_right, Nat.mul_comm 2]
    exact Nat.div_mul_le_self _ _
  have hlt : (x-1) + 2*w < 2*(d-1) := by omega
  have hm := Nat.mul_lt_mul_of_pos_left hlt hx
  nlinarith

/-- Lemma 4.3 with explicit sparsity hypotheses; R-size and X-nonempty retained. -/
theorem externalIn_ge_of_sparse (G : SimpleGraph V) [Fintype G.edgeSet]
    (d k C : ℕ) (hk : 1 ≤ k) (hd2 : 2 ≤ d) (hd : 4*k ≤ d+4) (hc : 2*C = d*(d+1))
    (R : Finset V) (hR : R.card = C)
    (hsparse : ∀ Z : Finset V, d ≤ Z.card → edgeCount G Z + C ≤ d * Z.card)
    (A : V → V → Prop) (hA : IsOrientation G A)
    (hdeg : ∀ v, indegree A v = prescribed d R v)
    (X : Finset V) (hX : X.Nonempty) (hhalf : 2*(X ∩ R).card ≤ R.card) :
    k ≤ (externalIn A X).card := by
  classical
  have hd0 : 0 < d := by omega
  have hsum := sum_prescribed d hd0 R X
  have hsum' : (∑ v ∈ X, indegree A v) + (X ∩ R).card = d*X.card := by
    simpa only [hdeg] using hsum
  by_cases hxd : d ≤ X.card
  · have hsub : X ⊆ X ∪ externalIn A X := Finset.subset_union_left
    have hcard := Finset.card_le_card hsub
    have hsp := hsparse (X ∪ externalIn A X) (hxd.trans hcard)
    have hin := sum_indegree_le_union_edges G A hA X
    have hu := Finset.card_union_le X (externalIn A X)
    have hm := Nat.mul_le_mul_left d hu
    rw [Nat.mul_add] at hm
    apply large_case d k C (X ∩ R).card _ hk hd2 hd hc (by omega)
    omega
  · have hx := Finset.card_pos.mpr hX
    have hcount := sum_indegree_le_internal_plus_external G A hA X
    have he := edgeCount_le_choose G X
    have hl : (d-1)*X.card ≤ ∑ v ∈ X, indegree A v := by
      rw [show (d-1)*X.card = ∑ _v ∈ X, (d-1) by simp [Nat.mul_comm]]
      apply Finset.sum_le_sum
      intro v hv
      rw [hdeg]
      by_cases hr : v ∈ R <;> simp [prescribed,hr]
    exact small_case d k X.card _ hk hd2 hd hx (by omega) (by omega)

#print axioms large_case
#print axioms small_case
#print axioms externalIn_ge_of_sparse
end Thomassen
