import HistoryMeasureBridge
import BernoulliQ
import ResidualHistory

open MeasureTheory ProbabilityTheory

namespace Thomassen

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Local discrete measurable structure on permutations, matching `HistoryMeasureBridge`. -/
local instance : MeasurableSpace (Equiv.Perm V) := ⊤

/-- A cylinder event depending only on the sampled subset `ω : V → Bool` has the same
measure under `layerHistoryMeasure j` as under `fairBitsMeasure`. -/
theorem layerHistoryMeasure_cylinder_real
    (j : ℕ) (E : Set (V → Bool)) :
    (layerHistoryMeasure (V := V) j).real
      (E ×ˢ (Set.univ : Set (Fin j → Equiv.Perm V))) =
        (fairBitsMeasure (V := V)).real E := by
  have hprob : IsProbabilityMeasure (uniformPermutationTupleMeasure (V := V) j) := by
    rw [uniformPermutationTupleMeasure_eq_uniformOn]
    infer_instance
  rw [layerHistoryMeasure]
  change ENNReal.toReal
    (((fairBitsMeasure (V := V)).prod (uniformPermutationTupleMeasure (V := V) j))
      (E ×ˢ Set.univ)) = _
  rw [Measure.prod_prod]
  simp [Measure.real, measure_univ]

/-- If a nonnegative function `f` on a finite space `H` has average at least `c` on a subset `Q`,
then its unconditional uniform average over `H` is at least `(|Q| / |H|) * c`. -/
theorem uniform_avg_ge_of_subset_avg_ge
    {H : Type*} [Fintype H]
    (f : H → ℝ) (Q : Finset H) (c : ℝ)
    (hf : ∀ h : H, 0 ≤ f h)
    (hQ : ∑ h ∈ Q, f h ≥ (Q.card : ℝ) * c) :
    (∑ h : H, f h) / (Fintype.card H : ℝ) ≥
      ((Q.card : ℝ) / (Fintype.card H : ℝ)) * c := by
  have hsum : ∑ h ∈ Q, f h ≤ ∑ h : H, f h := by
    exact Finset.sum_le_univ_sum_of_nonneg hf
  have hle : (Q.card : ℝ) * c ≤ ∑ h : H, f h := le_trans hQ hsum
  have hcard_nonneg : (0 : ℝ) ≤ (Fintype.card H : ℝ) := Nat.cast_nonneg _
  rw [show ((Q.card : ℝ) / (Fintype.card H : ℝ)) * c =
      ((Q.card : ℝ) * c) / (Fintype.card H : ℝ) by ring]
  exact div_le_div_of_nonneg_right hle hcard_nonneg

/-- Unconditional expectation lower bound on the joint history space combining the
paper's `Q` probability bound with a conditional average lower bound `c ≥ 0` on `Q`. -/
theorem history_Q_unconditional_lower_bound
    (j : ℕ) (v : V) (S : Finset V) (hvS : v ∉ S) (t k : ℕ)
    (htk : 0 < t * k) (hS : t * k ≤ S.card)
    (η c : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hc : 0 ≤ c)
    (f : (V → Bool) × (Fin j → Equiv.Perm V) → ℝ)
    (hf : ∀ h, 0 ≤ f h)
    (hcond :
      let E : Set (V → Bool) :=
        {ω | ω v = true ∧ ((1 - η) * (t * k : ℝ) / 2) < (S ∩ randomSubset ω).card}
      let Q : Finset ((V → Bool) × (Fin j → Equiv.Perm V)) :=
        (E ×ˢ (Set.univ : Set (Fin j → Equiv.Perm V))).toFinset
      ∑ h ∈ Q, f h ≥ (Q.card : ℝ) * c) :
    (∑ h : (V → Bool) × (Fin j → Equiv.Perm V), f h) /
      (Fintype.card ((V → Bool) × (Fin j → Equiv.Perm V)) : ℝ) ≥
        (1 / 2 : ℝ) * (1 - Real.exp (-η ^ 2 * (t * k : ℝ) / 4)) * c := by
  let E : Set (V → Bool) :=
    {ω | ω v = true ∧ ((1 - η) * (t * k : ℝ) / 2) < (S ∩ randomSubset ω).card}
  let A : Set ((V → Bool) × (Fin j → Equiv.Perm V)) := E ×ˢ Set.univ
  let Q : Finset ((V → Bool) × (Fin j → Equiv.Perm V)) := A.toFinset
  have hQcard : (Q.card : ℝ) = (A.ncard : ℝ) := by
    have hfin : A.Finite := Set.toFinite A
    rw [Set.ncard_eq_toFinset_card A hfin]
    exact_mod_cast (show Q.card = hfin.toFinset.card by
      congr 1
      ext x
      simp [Q])
  have hprobA :
      (Q.card : ℝ) / (Fintype.card ((V → Bool) × (Fin j → Equiv.Perm V)) : ℝ) =
        (fairBitsMeasure (V := V)).real E := by
    rw [hQcard, ← layerHistoryMeasure_real_eq_card_ratio (V := V) j A]
    exact layerHistoryMeasure_cylinder_real (V := V) j E
  have hE :
      (fairBitsMeasure (V := V)).real E ≥
        (1 / 2 : ℝ) * (1 - Real.exp (-η ^ 2 * (t * k : ℝ) / 4)) :=
    fairBits_paper_Q_probability_lower_bound (V := V) v S hvS t k htk hS η hη0 hη1
  have havg := uniform_avg_ge_of_subset_avg_ge f Q c hf hcond
  rw [hprobA] at havg
  have hmul :
      (1 / 2 : ℝ) * (1 - Real.exp (-η ^ 2 * (t * k : ℝ) / 4)) * c ≤
        (fairBitsMeasure (V := V)).real E * c :=
    mul_le_mul_of_nonneg_right hE hc
  exact le_trans hmul havg

end Thomassen
