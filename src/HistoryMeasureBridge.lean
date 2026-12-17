import UniformFiniteBridge
import Mathlib.Probability.UniformOn

open MeasureTheory ProbabilityTheory

namespace Thomassen

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Permutations are given the discrete measurable structure on this finite space. -/
local instance : MeasurableSpace (Equiv.Perm V) := ⊤

/-- The product of the uniform measures on two finite spaces is the uniform
measure on their Cartesian product. -/
theorem uniformOn_prod_univ {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] :
    (ProbabilityTheory.uniformOn (Set.univ : Set α)).prod
      (ProbabilityTheory.uniformOn (Set.univ : Set β)) =
        ProbabilityTheory.uniformOn (Set.univ : Set (α × β)) := by
  classical
  apply Measure.ext_of_singleton
  intro x
  rcases x with ⟨a, b⟩
  rw [← Set.singleton_prod_singleton, Measure.prod_prod]
  simp only [ProbabilityTheory.uniformOn_univ, Measure.count_singleton]
  rw [← ENNReal.mul_div_mul_comm (a := (1 : ENNReal)) (b := 1)
    (c := (Fintype.card α : ENNReal)) (d := (Fintype.card β : ENNReal))
    (by simp) (by simp)]
  simp [Fintype.card_prod]

/-- Uniform independent permutations in all previous layers. -/
noncomputable def uniformPermutationTupleMeasure
    (j : ℕ) :
    Measure (Fin j → Equiv.Perm V) := by
  classical
  exact Measure.pi (fun _ : Fin j =>
    ProbabilityTheory.uniformOn (Set.univ : Set (Equiv.Perm V)))

theorem uniformPermutationTupleMeasure_eq_uniformOn
    (j : ℕ) :
    uniformPermutationTupleMeasure j =
      ProbabilityTheory.uniformOn (Set.univ : Set (Fin j → Equiv.Perm V)) := by
  classical
  unfold uniformPermutationTupleMeasure
  symm
  simpa using (ProbabilityTheory.uniformOn_pi
    (Ω := Equiv.Perm V) (ι := Fin j)
    (f := fun _ : Fin j => (Set.univ : Set (Equiv.Perm V))))

/-- The joint finite history consists of the Bernoulli sample `U` and the
permutations used in the previous `j` layers. -/
noncomputable def layerHistoryMeasure
    (j : ℕ) :
    Measure ((V → Bool) × (Fin j → Equiv.Perm V)) :=
  (fairBitsMeasure (V := V)).prod (uniformPermutationTupleMeasure j)

theorem layerHistoryMeasure_eq_uniformOn
    (j : ℕ) :
    layerHistoryMeasure j =
      ProbabilityTheory.uniformOn
        (Set.univ : Set ((V → Bool) × (Fin j → Equiv.Perm V))) := by
  rw [layerHistoryMeasure, fairBitsMeasure_eq_uniformOn,
    uniformPermutationTupleMeasure_eq_uniformOn]
  exact uniformOn_prod_univ

/-- Every event in the joint finite history has probability equal to its exact
cardinality fraction. -/
theorem layerHistoryMeasure_real_eq_card_ratio
    (j : ℕ)
    (A : Set ((V → Bool) × (Fin j → Equiv.Perm V))) :
    (layerHistoryMeasure j).real A =
      (A.ncard : ℝ) /
        (Fintype.card ((V → Bool) × (Fin j → Equiv.Perm V)) : ℝ) := by
  rw [layerHistoryMeasure_eq_uniformOn]
  change ENNReal.toReal
    (ProbabilityTheory.uniformOn
      (Set.univ : Set ((V → Bool) × (Fin j → Equiv.Perm V))) A) = _
  rw [ProbabilityTheory.uniformOn_univ]
  have hfinite : A.Finite := Set.toFinite A
  rw [Measure.count_apply_finite A hfinite]
  rw [Set.ncard_eq_toFinset_card A hfinite]
  simp

end Thomassen
