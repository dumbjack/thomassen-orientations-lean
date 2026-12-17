import Elimination

namespace Thomassen
open Finset
variable {V : Type*} [DecidableEq V]

/-- The endpoint set of m unordered edges has at most 2m vertices. -/
theorem endpoints_card_le (F : Finset (Sym2 V)) :
    (F.biUnion Sym2.toFinset).card ≤ 2 * F.card := by
  calc
    _ ≤ ∑ e ∈ F, e.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ F, 2 := by
      apply Finset.sum_le_sum
      intro e he
      rw [Sym2.card_toFinset]
      split <;> omega
    _ = _ := by simp [Nat.mul_comm]

/-- Deterministic counting step after the expectation bound in Lemma 3.1.
The positive rank deficit ensures that the added edges cannot cover W. -/
theorem exists_untouched_vertex (F B : Finset (Sym2 V)) (W : Finset V)
    (hFB : F ⊆ B) (N C : ℕ) (hC : 0 < C)
    (hB : B.card + C ≤ N) (hF : 2*N ≤ 2*F.card + W.card) :
    ∃ w ∈ W, ∀ e ∈ B \ F, w ∉ e := by
  have hcard := Finset.card_sdiff_add_card_eq_card hFB
  have hlt : 2*(B \ F).card < W.card := by omega
  have hcov := endpoints_card_le (B \ F)
  obtain ⟨w,hw,hn⟩ := Finset.not_subset.mp (show ¬ W ⊆ (B \ F).biUnion Sym2.toFinset from
    fun hs => (not_le_of_gt (lt_of_le_of_lt hcov hlt)) (Finset.card_le_card hs))
  refine ⟨w,hw,?_⟩
  intro e he hw'
  exact hn (Finset.mem_biUnion.mpr ⟨e,he,Sym2.mem_toFinset.mpr hw'⟩)

/-- Integer form of the truncated uniform-position sum, Lemma 2.4. -/
theorem twice_sum_min (d m : ℕ) (hd : d ≤ m) :
    2 * (∑ j ∈ range m, min d j) + d*(d+1) = 2*d*m := by
  have hbase : ∀ n : ℕ, 2 * (∑ j ∈ range n, j) + n = n*n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ]; nlinarith
  have hm : m = d + (m-d) := by omega
  calc
    _ = 2 * ((∑ j ∈ range d, j) + d*(m-d)) + d*(d+1) := by
      congr 1
      congr 1
      conv_lhs => rw [hm]
      rw [Finset.sum_range_add]
      have h1 : (∑ j ∈ range d, min d j) = ∑ j ∈ range d, j := by
        apply Finset.sum_congr rfl
        intro j hj
        exact min_eq_right (Nat.le_of_lt (Finset.mem_range.mp hj))
      have h2 : (∑ j ∈ range (m-d), min d (d+j)) = d*(m-d) := by
        simp [min_eq_left (Nat.le_add_right d _), Nat.mul_comm]
      rw [h1,h2]
    _ = _ := by
      have hh := hbase d
      have he : d*(m-d) + d*d = d*m := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hd]
      nlinarith

/-- Finite expectation-to-witness step with no division or probabilistic axioms.
The score is twice the number of selected edges plus the number of outside vertices. -/
theorem exists_score_ge_average {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (score : Ω → ℕ) (q : ℕ) (h : Fintype.card Ω * q ≤ ∑ ω : Ω, score ω) :
    ∃ ω, q ≤ score ω := by
  classical
  by_contra! hn
  have hs : (∑ ω : Ω, score ω) < ∑ _ω : Ω, q :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun ω _ => hn ω)
  have hq : (∑ _ω : Ω, q) = Fintype.card Ω * q := by simp
  rw [hq] at hs
  omega

#print axioms endpoints_card_le
#print axioms exists_untouched_vertex
#print axioms twice_sum_min
#print axioms exists_score_ge_average
end Thomassen
