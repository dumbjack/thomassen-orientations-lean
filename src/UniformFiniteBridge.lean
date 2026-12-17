import BernoulliQ
import Mathlib.Probability.UniformOn

open MeasureTheory ProbabilityTheory
open scoped unitInterval

namespace Thomassen

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A fair Bernoulli bit is exactly the uniform probability measure on `Bool`. -/
theorem fairBitMeasure_eq_uniformOn :
    fairBitMeasure = ProbabilityTheory.uniformOn (Set.univ : Set Bool) := by
  let p : I := ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩
  change ProbabilityTheory.bernoulliMeasure true false p =
    ProbabilityTheory.uniformOn (Set.univ : Set Bool)
  apply Measure.ext_of_singleton
  intro b
  cases b with
  | false =>
      have hbernoulli := ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem
        (p := p) (x := true) (y := false) (hs := measurableSet_singleton false) (hx := by simp) (hy := by simp)
      have huniform := ProbabilityTheory.uniformOn_univ (s := ({false} : Set Bool))
      rw [hbernoulli, huniform]
      have hhalf : unitInterval.toNNReal (unitInterval.symm p) = (1 / 2 : NNReal) := by
        apply Subtype.ext
        norm_num [unitInterval.coe_symm_eq, p]
      rw [hhalf]
      norm_num
  | true =>
      have hbernoulli := ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem
        (p := p) (x := true) (y := false) (hs := measurableSet_singleton true) (hx := by simp) (hy := by simp)
      have huniform := ProbabilityTheory.uniformOn_univ (s := ({true} : Set Bool))
      rw [hbernoulli, huniform]
      have hhalf : unitInterval.toNNReal p = (1 / 2 : NNReal) := by
        apply Subtype.ext
        rfl
      rw [hhalf]
      norm_num

/-- The finite product of fair bits is the uniform measure on the entire function space. -/
theorem fairBitsMeasure_eq_uniformOn :
    fairBitsMeasure (V := V) =
      ProbabilityTheory.uniformOn (Set.univ : Set (V → Bool)) := by
  unfold fairBitsMeasure
  calc
    Measure.pi (fun _ : V => fairBitMeasure) =
        Measure.pi (fun _ : V => ProbabilityTheory.uniformOn (Set.univ : Set Bool)) := by
          congr 1
          funext v
          exact fairBitMeasure_eq_uniformOn
    _ = ProbabilityTheory.uniformOn
        ((Set.univ : Set V).pi (fun _ : V => (Set.univ : Set Bool))) := by
          symm
          exact ProbabilityTheory.uniformOn_pi
    _ = ProbabilityTheory.uniformOn (Set.univ : Set (V → Bool)) := by
          congr 1
          ext ω
          simp

/-- Probability of any event in the Bernoulli sample space is its cardinality
fraction. This is the counting bridge needed to combine the Q estimate with
finite-history sums. -/
theorem fairBitsMeasure_real_eq_card_ratio (A : Set (V → Bool)) :
    (fairBitsMeasure (V := V)).real A =
      (A.ncard : ℝ) / (Fintype.card (V → Bool) : ℝ) := by
  rw [fairBitsMeasure_eq_uniformOn]
  change ENNReal.toReal (ProbabilityTheory.uniformOn Set.univ A) = _
  rw [ProbabilityTheory.uniformOn_univ]
  have hfinite : A.Finite := Set.toFinite A
  rw [Measure.count_apply_finite A hfinite]
  rw [Set.ncard_eq_toFinset_card A hfinite]
  simp

end Thomassen
