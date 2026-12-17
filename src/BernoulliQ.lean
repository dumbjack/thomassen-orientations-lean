import BernoulliHoeffding

open MeasureTheory ProbabilityTheory
open scoped unitInterval

namespace Thomassen

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A fixed vertex's inclusion event is independent of the random subset count
on a set of vertices not containing that vertex. -/
theorem fairBits_vertex_and_subset_count_independent
    (v : V) (S : Finset V) (hvS : v ∉ S) :
    IndepFun (bitIndicator v)
      (fun ω => ∑ u ∈ S, bitIndicator u ω) (fairBitsMeasure (V := V)) := by
  have h := ((bitIndicators_iIndep (V := V)).indepFun_finsetSum_of_notMem₀
    (by intro u; fun_prop) hvS).symm
  have hsum : (∑ u ∈ S, fun ω => bitIndicator u ω) =
      (fun ω => ∑ u ∈ S, bitIndicator u ω) := by
    ext ω
    simp
  rw [hsum] at h
  exact h

/-- The event that `v` is sampled and the sample contains more than `a`
vertices from `S` has the product lower bound. This is the exact independence
step used for the paper's event Q. -/
theorem fairBits_Q_probability_lower_bound
    (v : V) (S : Finset V) (hvS : v ∉ S) (hS : 0 < S.card)
    (η a : ℝ) (hη : 0 ≤ η)
    (ha : a ≤ (1 - η) * (S.card : ℝ) / 2) :
    (fairBitsMeasure (V := V)).real
      {ω | ω v = true ∧ a < (S ∩ randomSubset ω).card} ≥
        (1 / 2 : ℝ) * (1 - Real.exp (-η ^ 2 * (S.card : ℝ) / 2)) := by
  let μ := fairBitsMeasure (V := V)
  let A : Set (V → Bool) := bitIndicator v ⁻¹' ({1} : Set ℝ)
  let B : Set (V → Bool) := (fun ω => ∑ u ∈ S, bitIndicator u ω) ⁻¹' Set.Ioi a
  have hAset : {ω | ω v = true} = A := by
    ext ω
    simp [A, bitIndicator]
  have hBset : {ω | a < (S ∩ randomSubset ω).card} = B := by
    ext ω
    simp [B, card_inter_randomSubset]
  have hA : μ.real A = (1 / 2 : ℝ) := by
    have hEval : MeasurePreserving (fun ω : V → Bool => ω v) μ fairBitMeasure := by
      exact MeasureTheory.measurePreserving_eval (fun _ : V => fairBitMeasure) v
    have hset : A = (fun ω : V → Bool => ω v) ⁻¹' ({true} : Set Bool) := by
      ext ω
      simp [A, bitIndicator]
    calc
      μ.real A = μ.real ((fun ω : V → Bool => ω v) ⁻¹' ({true} : Set Bool)) := by rw [hset]
      _ = (μ.map (fun ω : V → Bool => ω v)).real {true} := by
        symm
        exact MeasureTheory.map_measureReal_apply (by fun_prop) (measurableSet_singleton true)
      _ = fairBitMeasure.real {true} := by rw [hEval.map_eq]
      _ = (1 / 2 : ℝ) := by
        simp [fairBitMeasure, ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem]
  have hIndep := fairBits_vertex_and_subset_count_independent (V := V) v S hvS
  have hAB : μ (A ∩ B) = μ A * μ B := by
    exact hIndep.measure_inter_preimage_eq_mul
      ({1} : Set ℝ) (Set.Ioi a) (measurableSet_singleton 1) measurableSet_Ioi
  have hABreal : μ.real (A ∩ B) = μ.real A * μ.real B := by
    have h := congrArg ENNReal.toReal hAB
    simpa [Measure.real, ENNReal.toReal_mul] using h
  let Bad : Set (V → Bool) := {ω | (S ∩ randomSubset ω).card ≤ a}
  have hBadSub : Bad ⊆ {ω | ((S ∩ randomSubset ω).card : ℝ) ≤ (1 - η) * (S.card : ℝ) / 2} := by
    intro ω hω
    change ((S ∩ randomSubset ω).card : ℝ) ≤ a at hω
    change ((S ∩ randomSubset ω).card : ℝ) ≤ (1 - η) * (S.card : ℝ) / 2
    linarith
  have hbad : μ.real Bad ≤ Real.exp (-η ^ 2 * (S.card : ℝ) / 2) := by
    calc
      μ.real Bad ≤ μ.real {ω | ((S ∩ randomSubset ω).card : ℝ) ≤ (1 - η) * (S.card : ℝ) / 2} :=
        MeasureTheory.measureReal_mono hBadSub
      _ ≤ Real.exp (-η ^ 2 * (S.card : ℝ) / 2) :=
        fairBits_subset_lower_tail (V := V) S hS η hη
  have hBcomp : B = Badᶜ := by
    ext ω
    simp [B, Bad, card_inter_randomSubset]
  have hB : 1 - Real.exp (-η ^ 2 * (S.card : ℝ) / 2) ≤ μ.real B := by
    rw [hBcomp, MeasureTheory.measureReal_compl (μ := μ) (s := Bad) (by
      classical
      change MeasurableSet {ω | (S ∩ randomSubset ω).card ≤ a}
      exact MeasurableSet.of_discrete)]
    have hUniv : μ.real Set.univ = 1 := by simp [μ]
    rw [hUniv]
    linarith
  have hQ : {ω | ω v = true ∧ a < (S ∩ randomSubset ω).card} = A ∩ B := by
    ext ω
    simp [A, B, bitIndicator, card_inter_randomSubset]
  have hnonneg : 0 ≤ μ.real B := MeasureTheory.measureReal_nonneg
  rw [hQ, hABreal, hA]
  nlinarith


/-- Paper-parameter version of the Q estimate: if the fixed set has at least
`t*k` elements, the event `v ∈ U` and `|S ∩ U| > t(1-η)k/2` has the
probability lower bound used in Claim 3.3. -/
theorem fairBits_paper_Q_probability_lower_bound
    (v : V) (S : Finset V) (hvS : v ∉ S) (t k : ℕ)
    (htk : 0 < t * k) (hS : t * k ≤ S.card)
    (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    (fairBitsMeasure (V := V)).real
      {ω | ω v = true ∧ ((1 - η) * (t * k : ℝ) / 2) < (S ∩ randomSubset ω).card} ≥
        (1 / 2 : ℝ) * (1 - Real.exp (-η ^ 2 * (t * k : ℝ) / 4)) := by
  have htkpos : 0 < (S.card : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le htk hS)
  have hSreal : (t * k : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS
  have hηnonneg : 0 ≤ 1 - η := by linarith
  have hthreshold : (1 - η) * (t * k : ℝ) / 2 ≤ (1 - η) * (S.card : ℝ) / 2 := by
    have hmul : 0 ≤ (1 - η) * ((S.card : ℝ) - (t * k : ℝ)) :=
      mul_nonneg hηnonneg (sub_nonneg.mpr hSreal)
    nlinarith
  have hQ := fairBits_Q_probability_lower_bound (V := V) v S hvS
    (lt_of_lt_of_le htk hS) η ((1 - η) * (t * k : ℝ) / 2) hη0 hthreshold
  have hηsq : 0 ≤ η ^ 2 := sq_nonneg η
  have hExpArg : -η ^ 2 * (S.card : ℝ) / 2 ≤ -η ^ 2 * (t * k : ℝ) / 4 := by
    nlinarith
  have hExp : Real.exp (-η ^ 2 * (S.card : ℝ) / 2) ≤
      Real.exp (-η ^ 2 * (t * k : ℝ) / 4) := Real.exp_le_exp.mpr hExpArg
  nlinarith

end Thomassen
