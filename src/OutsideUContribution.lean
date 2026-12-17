import ParameterBounds
import BernoulliQ

open MeasureTheory ProbabilityTheory

namespace Thomassen

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Under the fair product Bernoulli measure, any fixed vertex lies outside `U`
with exact probability `1 / 2`. -/
theorem outsideU_prob_eq_half (v : V) :
    (fairBitsMeasure (V := V)).real {ω | ω v = false} = (1 / 2 : ℝ) := by
  let μ := fairBitsMeasure (V := V)
  have hEval : MeasurePreserving (fun ω : V → Bool => ω v) μ fairBitMeasure := by
    exact MeasureTheory.measurePreserving_eval (fun _ : V => fairBitMeasure) v
  have hset : {ω : V → Bool | ω v = false} =
      (fun ω : V → Bool => ω v) ⁻¹' ({false} : Set Bool) := rfl
  calc
    μ.real {ω | ω v = false}
        = μ.real ((fun ω : V → Bool => ω v) ⁻¹' ({false} : Set Bool)) := by rw [hset]
    _ = (μ.map (fun ω : V → Bool => ω v)).real {false} := by
      symm
      exact MeasureTheory.map_measureReal_apply (by fun_prop) (measurableSet_singleton false)
    _ = fairBitMeasure.real {false} := by rw [hEval.map_eq]
    _ = (1 / 2 : ℝ) := by
      simp [fairBitMeasure]
      norm_num

/-- Per-vertex total expected degree lower bound combining the inside-`U` and outside-`U`
contributions with `ParameterBounds.claim33_total_error_bound`. -/
theorem vertex_total_expected_deg_ge
    (d t : ℕ) (hd : 3 ≤ d) (ht : 2 ≤ t)
    (inside_contrib outside_contrib : ℝ)
    (h_in : inside_contrib ≥
      (t : ℝ) * (1 / 2 : ℝ) *
        (1 - Real.exp (-((81 / 320 : ℝ) * t * d * (d + 1)))) *
        ((d : ℝ) - (d : ℝ) * (d + 1) /
          (2 * ((t : ℝ) * ((11 / 8 : ℝ) * d * (d + 1) - d)))))
    (h_out : outside_contrib ≥ (1 / 2 : ℝ) * (t * d : ℕ)) :
    inside_contrib + outside_contrib ≥ (t * d : ℕ) - 1 / 4 := by
  let c : ℝ := (81 / 320 : ℝ) * t * d * (d + 1)
  let r : ℝ := (11 / 8 : ℝ) * d * (d + 1)
  let x : ℝ := (t * d : ℕ)
  let loss : ℝ := ((d : ℝ) * (d + 1)) / (4 * (r - d))
  have hden_pos : 0 < r - d := by
    have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    dsimp [r]
    nlinarith
  have hloss_nonneg : 0 ≤ loss := by
    dsimp [loss]
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    positivity
  have hexp_pos : 0 < Real.exp (-c) := Real.exp_pos (-c)
  have hx_nonneg : 0 ≤ x := Nat.cast_nonneg _
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hsimp :
      (t : ℝ) * (1 / 2 : ℝ) * (1 - Real.exp (-c)) *
        ((d : ℝ) - (d : ℝ) * (d + 1) / (2 * ((t : ℝ) * (r - d)))) =
      (1 / 2 : ℝ) * (1 - Real.exp (-c)) * (x - ((d : ℝ) * (d + 1)) / (2 * (r - d))) := by
    dsimp [x]
    push_cast
    field_simp [ne_of_gt ht_pos, ne_of_gt hden_pos]
  have hmain :
      (1 / 2 : ℝ) * (1 - Real.exp (-c)) * (x - ((d : ℝ) * (d + 1)) / (2 * (r - d))) +
        (1 / 2 : ℝ) * x =
      x - (1 / 2 : ℝ) * Real.exp (-c) * x - loss +
        Real.exp (-c) * loss := by
    dsimp [loss]
    field_simp [ne_of_gt hden_pos]
    ring
  have herror := claim33_total_error_bound d t hd ht
  have herror' : Real.exp (-c) * x + loss ≤ 1 / 4 := by
    simpa [c, r, x, loss] using herror
  have hterm1 : (1 / 2 : ℝ) * Real.exp (-c) * x ≤ Real.exp (-c) * x := by
    have : 0 ≤ Real.exp (-c) * x := mul_nonneg (le_of_lt hexp_pos) hx_nonneg
    linarith
  have hterm2 : 0 ≤ Real.exp (-c) * loss := mul_nonneg (le_of_lt hexp_pos) hloss_nonneg
  have h_in' :
      inside_contrib ≥
        (1 / 2 : ℝ) * (1 - Real.exp (-c)) * (x - ((d : ℝ) * (d + 1)) / (2 * (r - d))) := by
    rw [← hsimp]
    simpa [c, r] using h_in
  linarith [h_in', h_out, hmain, herror', hterm1, hterm2]

/-- Summing per-vertex lower bounds over all vertices gives the global Claim 3.3 bound. -/
theorem sum_vertices_expected_edges_ge
    (d t : ℕ) (f : V → ℝ)
    (hf : ∀ v : V, f v ≥ ((t * d : ℕ) : ℝ) - 1 / 4) :
    ∑ v : V, f v ≥ (((t * d : ℕ) : ℝ) - 1 / 4) * (Fintype.card V : ℝ) := by
  calc
    (((t * d : ℕ) : ℝ) - 1 / 4) * (Fintype.card V : ℝ)
        = (Fintype.card V : ℝ) * (((t * d : ℕ) : ℝ) - 1 / 4) := by ring
    _ = ∑ _v : V, (((t * d : ℕ) : ℝ) - 1 / 4) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ∑ v : V, f v := Finset.sum_le_sum (fun v _ => hf v)

end Thomassen
