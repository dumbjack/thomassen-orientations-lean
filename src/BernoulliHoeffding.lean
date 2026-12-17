import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian

set_option maxHeartbeats 1000000

open MeasureTheory ProbabilityTheory
open scoped unitInterval

namespace Thomassen

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def fairBitMeasure : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false (⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩ : I)

instance : IsProbabilityMeasure (fairBitMeasure) := by
  unfold fairBitMeasure
  infer_instance

noncomputable def fairBitsMeasure : Measure (V → Bool) :=
  Measure.pi (fun _ : V => fairBitMeasure)

instance : IsProbabilityMeasure (fairBitsMeasure (V := V)) := by
  unfold fairBitsMeasure
  infer_instance


def bitIndicator (v : V) (ω : V → Bool) : ℝ :=
  if ω v then 1 else 0


lemma bitIndicators_iIndep :
    iIndepFun (fun v (ω : V → Bool) => bitIndicator v ω) (fairBitsMeasure (V := V)) := by
  classical
  unfold fairBitsMeasure bitIndicator
  exact iIndepFun_pi (μ := fun _ : V => fairBitMeasure)
    (X := fun _ b => if b then (1 : ℝ) else 0) (by intro i; fun_prop)

lemma bitIndicator_mean (v : V) :
    ∫ ω, bitIndicator v ω ∂fairBitsMeasure (V := V) = (1 / 2 : ℝ) := by
  change (∫ ω, (if ω v then (1 : ℝ) else 0) ∂fairBitsMeasure (V := V)) = _
  rw [fairBitsMeasure, integral_comp_eval (μ := fun _ : V => fairBitMeasure) (i := v)
    (f := fun b : Bool => if b then (1 : ℝ) else 0) (by fun_prop)]
  simp [fairBitMeasure, ProbabilityTheory.integral_bernoulliMeasure]


lemma bitIndicator_subGaussian (v : V) :
    HasSubgaussianMGF (fun ω => bitIndicator v ω - (1 / 2 : ℝ)) ((1 / 2 : NNReal) ^ 2)
      (fairBitsMeasure (V := V)) := by
  have hm : AEMeasurable (bitIndicator v) (fairBitsMeasure (V := V)) := by fun_prop
  have hb : ∀ᵐ ω ∂fairBitsMeasure (V := V), bitIndicator v ω ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [] with ω
    simp only [bitIndicator]
    split_ifs <;> norm_num
  have h := hasSubgaussianMGF_of_mem_Icc (X := bitIndicator v) hm hb
  have hmean := bitIndicator_mean (V := V) v
  convert h using 1
  · funext ω
    simp [hmean]
  · simp


/-- The downward deviation from the fair-bit mean. -/
noncomputable def downBit (v : V) (ω : V → Bool) : ℝ := (1 / 2 : ℝ) - bitIndicator v ω

lemma downBits_iIndep :
    iIndepFun (fun v (ω : V → Bool) => downBit v ω) (fairBitsMeasure (V := V)) := by
  classical
  unfold fairBitsMeasure downBit bitIndicator
  exact iIndepFun_pi (μ := fun _ : V => fairBitMeasure)
    (X := fun _ b => (1 / 2 : ℝ) - (if b then (1 : ℝ) else 0)) (by intro i; fun_prop)

lemma downBit_subGaussian (v : V) :
    HasSubgaussianMGF (downBit v) ((1 / 2 : NNReal) ^ 2) (fairBitsMeasure (V := V)) := by
  have h := (bitIndicator_subGaussian (V := V) v).neg
  convert h using 1
  · funext ω
    change (1 / 2 : ℝ) - bitIndicator v ω = -(bitIndicator v ω - (1 / 2 : ℝ))
    ring

/-- Hoeffding's lower-tail inequality for the number of fair bits selected in a fixed set. -/
theorem fairBits_sum_lower_tail (S : Finset V) (hS : 0 < S.card) (η : ℝ) (hη : 0 ≤ η) :
    (fairBitsMeasure (V := V)).real
      {ω | η * (S.card : ℝ) / 2 ≤ ∑ v ∈ S, downBit v ω} ≤
        Real.exp (-η ^ 2 * (S.card : ℝ) / 2) := by
  have h := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    (μ := fairBitsMeasure (V := V)) (X := downBit)
    (downBits_iIndep (V := V)) (c := fun _ => ((1 / 2 : NNReal) ^ 2))
    (s := S) (by intro v hv; exact downBit_subGaussian (V := V) v)
    (ε := η * (S.card : ℝ) / 2) (by positivity)
  have hsum :
      (↑(∑ v ∈ S, ((1 / 2 : NNReal) ^ 2)) : ℝ) =
        (S.card : ℝ) * (2 ^ 2 : ℝ)⁻¹ := by
    simp
  have hcard : (S.card : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hS)
  have hexp :
      - (η * (S.card : ℝ) / 2) ^ 2 /
        (2 * ((S.card : ℝ) * (2 ^ 2 : ℝ)⁻¹)) =
          -(η ^ 2 * (S.card : ℝ)) / 2 := by
    field_simp [hcard]
  rw [hsum] at h
  rw [hexp] at h
  calc
    (fairBitsMeasure (V := V)).real
        {ω | η * (S.card : ℝ) / 2 ≤ ∑ v ∈ S, downBit v ω}
        ≤ Real.exp (-(η ^ 2 * (S.card : ℝ)) / 2) := h
    _ = Real.exp (-η ^ 2 * (S.card : ℝ) / 2) := by
      congr 1
      ring


/-- The random subset of vertices encoded by a product sample of fair bits. -/
def randomSubset (ω : V → Bool) : Finset V :=
  Finset.univ.filter (fun v => ω v)

lemma card_inter_randomSubset (S : Finset V) (ω : V → Bool) :
    ((S ∩ randomSubset ω).card : ℝ) = ∑ v ∈ S, bitIndicator v ω := by
  classical
  have hfilter : S ∩ randomSubset ω = S.filter (fun v => ω v) := by
    ext x
    simp [randomSubset]
  rw [hfilter, Finset.card_filter]
  simp [bitIndicator]

lemma downBit_sum_eq_card_complement (S : Finset V) (ω : V → Bool) :
    (∑ v ∈ S, downBit v ω) =
      (S.card : ℝ) / 2 - (S ∩ randomSubset ω).card := by
  simp_rw [downBit]
  rw [Finset.sum_sub_distrib]
  simp [card_inter_randomSubset]
  ring

/-- The lower-tail estimate in the paper's finite-subset notation. -/
theorem fairBits_subset_lower_tail (S : Finset V) (hS : 0 < S.card)
    (η : ℝ) (hη : 0 ≤ η) :
    (fairBitsMeasure (V := V)).real
      {ω | ((S ∩ randomSubset ω).card : ℝ) ≤ (1 - η) * (S.card : ℝ) / 2} ≤
        Real.exp (-η ^ 2 * (S.card : ℝ) / 2) := by
  apply (MeasureTheory.measureReal_mono ?_).trans (fairBits_sum_lower_tail (V := V) S hS η hη)
  intro ω hω
  change ((S ∩ randomSubset ω).card : ℝ) ≤ (1 - η) * (S.card : ℝ) / 2 at hω
  change η * (S.card : ℝ) / 2 ≤ ∑ v ∈ S, downBit v ω
  rw [downBit_sum_eq_card_complement]
  nlinarith

end Thomassen
