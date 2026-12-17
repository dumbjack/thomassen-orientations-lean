import Mathlib.Analysis.Complex.Exponential

namespace Thomassen

/-- The rational value of the parameter `r` used in Claim 3.3 when η = 9/20
and k = 5 d (d+1). -/
def claim33R (d : ℕ) : ℚ := (11 / 8 : ℚ) * d * (d + 1)

/-- The denominator parameter in the paper has the exact lower bound
`r - d ≥ 9/8 d(d+1)` for `d ≥ 3`. -/
theorem claim33R_sub_d_ge (d : ℕ) (hd : 3 ≤ d) :
    claim33R d - d ≥ (9 / 8 : ℚ) * d * (d + 1) := by
  have hdq : (3 : ℚ) ≤ d := by exact_mod_cast hd
  have hfactor : (1 : ℚ) / 4 ≤ (d + 1) / 4 := by linarith
  unfold claim33R
  nlinarith

/-- With `k = 5d(d+1)` and `η = 9/20`, the exponent margin in Claim 3.3
is at least `163/40` for `d ≥ 3`, `t ≥ 2`. -/
theorem claim33_exponent_margin (d t : ℕ) (hd : 3 ≤ d) (ht : 2 ≤ t) :
    (81 / 320 : ℚ) * t * d * (d + 1) - (t * d : ℚ) / 3 ≥
      (163 / 40 : ℚ) := by
  have hdq : (3 : ℚ) ≤ d := by exact_mod_cast hd
  have htq : (2 : ℚ) ≤ t := by exact_mod_cast ht
  have hcoef : (163 / 240 : ℚ) ≤
      (81 / 320 : ℚ) * (d + 1) - 1 / 3 := by
    nlinarith
  have htd : (6 : ℚ) ≤ t * d := by nlinarith
  have hprod := mul_le_mul htd hcoef (by norm_num) (by positivity)
  calc
    (163 / 40 : ℚ) = 6 * (163 / 240) := by norm_num
    _ ≤ (t * d) * ((81 / 320 : ℚ) * (d + 1) - 1 / 3) := hprod
    _ = (81 / 320 : ℚ) * t * d * (d + 1) - (t * d : ℚ) / 3 := by ring

/-- A four-term Taylor lower bound is already enough to dominate `n` by
`exp(n/3)` for every integer `n ≥ 6`. -/
theorem nat_le_exp_nat_div_three (n : ℕ) (hn : 6 ≤ n) :
    (n : ℝ) ≤ Real.exp ((n : ℝ) / 3) := by
  let x : ℝ := (n : ℝ) / 3
  have hx : 2 ≤ x := by
    dsimp [x]
    have hnR : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hfactor : 0 < x ^ 2 + 5 * x - 2 := by nlinarith
  have hpoly : 0 < x ^ 3 + 3 * x ^ 2 - 12 * x + 6 := by
    have h := mul_nonneg (sub_nonneg.mpr hx) (le_of_lt hfactor)
    nlinarith
  have hTaylor :
      (∑ i ∈ Finset.range 4, x ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp x :=
    Real.sum_le_exp_of_nonneg (by positivity) 4
  have hlinear :
      (n : ℝ) < ∑ i ∈ Finset.range 4, x ^ i / (Nat.factorial i : ℝ) := by
    have hn3 : (n : ℝ) = 3 * x := by dsimp [x]; ring
    rw [hn3]
    norm_num [Finset.sum_range_succ, x]
    nlinarith [hpoly]
  exact le_trans (le_of_lt hlinear) hTaylor

/-- The exact numerical inequality used in the final line of Claim 3.3. -/
theorem exp_neg_163_40_le_one_thirty_six :
    Real.exp (-(163 / 40 : ℝ)) ≤ 1 / 36 := by
  have hTaylor :
      (36 : ℝ) ≤ ∑ i ∈ Finset.range 5,
        (163 / 40 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hExp :
      (∑ i ∈ Finset.range 5,
        (163 / 40 : ℝ) ^ i / (Nat.factorial i : ℝ)) ≤
          Real.exp (163 / 40 : ℝ) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 5
  have h36 : (36 : ℝ) ≤ Real.exp (163 / 40 : ℝ) := le_trans hTaylor hExp
  rw [Real.exp_neg]
  simpa [one_div] using
    (inv_le_inv₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 36)).2 h36

/-- The two exact error terms in the final Claim 3.3 estimate sum to 1/4. -/
theorem claim33_error_terms :
    Real.exp (-(163 / 40 : ℝ)) + (2 / 9 : ℝ) ≤ 1 / 4 := by
  have h := exp_neg_163_40_le_one_thirty_six
  norm_num at h ⊢
  linarith

/-- The complete numerical error estimate in Claim 3.3:
the Chernoff term and the denominator loss together are at most `1/4`. -/
theorem claim33_total_error_bound (d t : ℕ) (hd : 3 ≤ d) (ht : 2 ≤ t) :
    Real.exp (-((81 / 320 : ℝ) * t * d * (d + 1))) * (t * d : ℕ) +
      ((d : ℝ) * (d + 1)) /
        (4 * ((11 / 8 : ℝ) * d * (d + 1) - d)) ≤ 1 / 4 := by
  let c : ℝ := (81 / 320 : ℝ) * t * d * (d + 1)
  let x : ℝ := (t * d : ℕ)
  let r : ℝ := (11 / 8 : ℝ) * d * (d + 1)
  have hmarginQ := claim33_exponent_margin d t hd ht
  have hmargin : (163 / 40 : ℝ) ≤ c - x / 3 := by
    have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have htR : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    dsimp [c, x]
    have hcoef : (163 / 240 : ℝ) ≤
        (81 / 320 : ℝ) * ((d : ℝ) + 1) - 1 / 3 := by nlinarith
    have htdR : (6 : ℝ) ≤ (t : ℝ) * d := by
      nlinarith [mul_nonneg (sub_nonneg.mpr htR) (sub_nonneg.mpr hdR)]
    have hprod := mul_le_mul htdR hcoef (by norm_num) (by positivity)
    calc
      (163 / 40 : ℝ) = 6 * (163 / 240) := by norm_num
      _ ≤ (t : ℝ) * d * ((81 / 320 : ℝ) * ((d : ℝ) + 1) - 1 / 3) := hprod
      _ = (81 / 320 : ℝ) * (t : ℝ) * d * (d + 1) -
          ((t * d : ℕ) : ℝ) / 3 := by push_cast; ring
  have htd : 6 ≤ t * d := by
    exact le_trans (by norm_num : 6 ≤ 2 * 3) (Nat.mul_le_mul ht hd)
  have hxe : x ≤ Real.exp (x / 3) := by
    dsimp [x]
    exact nat_le_exp_nat_div_three (t * d) htd
  have hpenalty : x * Real.exp (-c) ≤ Real.exp (-(163 / 40 : ℝ)) := by
    calc
      x * Real.exp (-c) ≤ Real.exp (x / 3) * Real.exp (-c) :=
        mul_le_mul_of_nonneg_right hxe (le_of_lt (Real.exp_pos _))
      _ = Real.exp (x / 3 - c) := by rw [← Real.exp_add, sub_eq_add_neg]
      _ ≤ Real.exp (-(163 / 40 : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith)
  have hr : (9 / 8 : ℝ) * d * (d + 1) ≤ r - d := by
    have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    dsimp [r]
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := by linarith
    nlinarith [mul_nonneg hd0 (sub_nonneg.mpr hdR)]
  have hden : 0 < 4 * (r - d) := by
    have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have hd1pos : (0 : ℝ) < d + 1 := by positivity
    nlinarith
  have hratio :
      ((d : ℝ) * (d + 1)) / (4 * (r - d)) ≤ (2 / 9 : ℝ) := by
    apply (div_le_iff₀ hden).2
    nlinarith [hr]
  calc
    Real.exp (-c) * x + ((d : ℝ) * (d + 1)) / (4 * (r - d))
        ≤ Real.exp (-(163 / 40 : ℝ)) + 2 / 9 :=
          add_le_add (by simpa [mul_comm] using hpenalty) hratio
    _ ≤ 1 / 4 := claim33_error_terms

end Thomassen
