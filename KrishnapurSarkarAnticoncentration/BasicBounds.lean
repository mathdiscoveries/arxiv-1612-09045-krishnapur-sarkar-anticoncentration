/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KrishnapurSarkarAnticoncentration.Defs
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.Round
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary Character, Trigonometric, Exponential, and Fejér Kernel Bounds

Self-contained real and complex analytic ingredients for `KrishnapurSarkarAnticoncentration`:
- Additive character `charE x = Complex.exp ((2 * π * x : ℝ) * Complex.I)` of unit modulus.
- Trigonometric lower bound `1 - cos(2πx) ≥ 8 (x - round x)²` via Jordan's inequality.
- Exponential bounds `r ≤ exp(-(1 - r²)/2)` and `u * exp(-u/4) ≤ 4`.
- Nonnegative Fejér/sinc² kernel `fejerK x = (∫_{-1/2}^{1/2} cos(2πux) du)²`:
  `fejerK x ≥ 4 / π²` on `|x| ≤ 1/2`, and
  `fejerK x = (∫ u in (-1/2)..(1/2), ∫ v in (-1/2)..(1/2), charE ((u - v) * x)).re`.
- Elementary Bochner Cauchy–Schwarz `‖∫ f x * g x ∂μ‖ ≤ √(∫ ‖f x‖² ∂μ) * √(∫ ‖g x‖² ∂μ)`.
-/

@[expose] public section

open scoped Real MeasureTheory
open MeasureTheory

namespace KrishnapurSarkarAnticoncentration

/-- Additive character `e(x) = exp(2π i x)`. -/
noncomputable def charE (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

lemma charE_zero : charE 0 = 1 := by
  simp [charE]

lemma charE_add (x y : ℝ) : charE (x + y) = charE x * charE y := by
  unfold charE
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma charE_neg (x : ℝ) : charE (-x) = star (charE x) := by
  unfold charE
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma charE_norm (x : ℝ) : ‖charE x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

lemma charE_re (x : ℝ) : (charE x).re = Real.cos (2 * Real.pi * x) :=
  Complex.exp_ofReal_mul_I_re (2 * Real.pi * x)

lemma charE_im (x : ℝ) : (charE x).im = Real.sin (2 * Real.pi * x) :=
  Complex.exp_ofReal_mul_I_im (2 * Real.pi * x)

@[fun_prop]
lemma continuous_charE : Continuous charE := by
  unfold charE
  fun_prop

@[fun_prop]
lemma measurable_round : Measurable (round : ℝ → ℤ) := by
  have h : (round : ℝ → ℤ) = fun x => ⌊x + 1 / 2⌋ := funext round_eq
  rw [h]
  exact Int.measurable_floor.comp (measurable_id.add_const (1 / 2 : ℝ))

@[fun_prop]
lemma measurable_round_real : Measurable (fun x : ℝ => (round x : ℝ)) :=
  measurable_from_top.comp measurable_round

lemma charE_finset_sum {n : ℕ} (f : Fin n → ℝ) :
    charE (∑ i : Fin n, f i) = ∏ i : Fin n, charE (f i) := by
  unfold charE
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]

/-- `r ≤ exp(-(1 - r²) / 2)` for every `0 ≤ r ≤ 1`. -/
lemma le_exp_neg_one_sub_sq_div_two {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    r ≤ Real.exp (-(1 - r ^ 2) / 2) := by
  have h1 : r ^ 2 ≤ Real.exp (-(1 - r ^ 2)) := by
    have h := Real.add_one_le_exp (-(1 - r ^ 2))
    linarith
  have hsq : r ^ 2 ≤ (Real.exp (-(1 - r ^ 2) / 2)) ^ 2 := by
    rwa [← Real.exp_nat_mul, show (2 : ℕ) * (-(1 - r ^ 2) / 2) = -(1 - r ^ 2) by ring]
  have hexp_pos : 0 ≤ Real.exp (-(1 - r ^ 2) / 2) := (Real.exp_pos _).le
  nlinarith [sq_nonneg (Real.exp (-(1 - r ^ 2) / 2) - r)]

/-- `u * exp(-u / 4) ≤ 4` for all `u ≥ 0`. -/
lemma mul_exp_neg_div_four_le {u : ℝ} (hu : 0 ≤ u) :
    u * Real.exp (-u / 4) ≤ 4 := by
  have h1 : u / 4 ≤ Real.exp (u / 4) := by
    have := Real.add_one_le_exp (u / 4)
    linarith
  have h2 : u / 4 * Real.exp (-u / 4) ≤ 1 := by
    have hmul : (u / 4) * Real.exp (-u / 4) ≤ Real.exp (u / 4) * Real.exp (-u / 4) :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    rw [← Real.exp_add, show u / 4 + -u / 4 = 0 by ring, Real.exp_zero] at hmul
    exact hmul
  linarith

/-- Trigonometric lower bound `1 - cos(2π x) ≥ 8 (x - round x)²` for all `x : ℝ`. -/
lemma one_sub_cos_two_pi_ge (x : ℝ) :
    8 * (x - (round x : ℝ)) ^ 2 ≤ 1 - Real.cos (2 * Real.pi * x) := by
  set y : ℝ := x - (round x : ℝ)
  have hy_abs : |y| ≤ 1 / 2 := abs_sub_round x
  have hper : Real.cos (2 * Real.pi * x) = Real.cos (2 * Real.pi * y) := by
    have hx : 2 * Real.pi * x = 2 * Real.pi * y + (round x : ℤ) * (2 * Real.pi) := by
      dsimp [y]; ring
    rw [hx, Real.cos_add_int_mul_two_pi]
  rw [hper]
  have hdouble : 1 - Real.cos (2 * Real.pi * y) = 2 * (Real.sin (Real.pi * y)) ^ 2 := by
    have h := Real.cos_two_mul (Real.pi * y)
    have hpy : 2 * (Real.pi * y) = 2 * Real.pi * y := by ring
    rw [hpy] at h
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * y)
    linarith
  rw [hdouble]
  have hθ0 : 0 ≤ Real.pi * |y| := mul_nonneg Real.pi_pos.le (abs_nonneg y)
  have hθ1 : Real.pi * |y| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hjordan : 2 / Real.pi * (Real.pi * |y|) ≤ Real.sin (Real.pi * |y|) :=
    Real.mul_le_sin hθ0 hθ1
  have h2y : 2 * |y| ≤ Real.sin (Real.pi * |y|) := by
    have hsimp : 2 / Real.pi * (Real.pi * |y|) = 2 * |y| := by
      field_simp [Real.pi_ne_zero]
    linarith
  have hsin_eq : |Real.sin (Real.pi * y)| = Real.sin (Real.pi * |y|) := by
    by_cases hy0 : 0 ≤ y
    · rw [abs_of_nonneg hy0]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hy0)
        (by nlinarith [Real.pi_pos, abs_of_nonneg hy0]))
    · push Not at hy0
      rw [abs_of_neg hy0, show Real.pi * -y = -(Real.pi * y) by ring, Real.sin_neg]
      have hpos : 0 ≤ -Real.sin (Real.pi * y) := by
        rw [← Real.sin_neg]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
          (by nlinarith [Real.pi_pos, abs_of_neg hy0])
      exact abs_of_nonpos (by linarith)
  have hsq : (2 * |y|) ^ 2 ≤ (Real.sin (Real.pi * y)) ^ 2 := by
    rw [← sq_abs (Real.sin (Real.pi * y)), hsin_eq]
    nlinarith [abs_nonneg y]
  rw [mul_pow, sq_abs] at hsq
  linarith

/-- Euclidean distance squared to `ℤⁿ` realized by coordinatewise rounding. -/
noncomputable def distToIntVecSq {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  euclidNormSq (fun i => v i - (round (v i) : ℝ))

lemma distToIntVecSq_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ distToIntVecSq v := by
  unfold distToIntVecSq euclidNormSq
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma distToIntVecSq_le_of_int {n : ℕ} (v : Fin n → ℝ) (z : Fin n → ℤ) :
    distToIntVecSq v ≤ euclidNormSq (fun i => v i - (z i : ℝ)) := by
  unfold distToIntVecSq euclidNormSq
  refine Finset.sum_le_sum fun i _ => ?_
  have h := round_le (v i) (z i)
  rw [← sq_abs (v i - (round (v i) : ℝ)), ← sq_abs (v i - (z i : ℝ))]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

lemma distToIntVecSq_neg {n : ℕ} (v : Fin n → ℝ) :
    distToIntVecSq (fun i => -v i) = distToIntVecSq v := by
  apply le_antisymm
  · refine (distToIntVecSq_le_of_int (fun i => -v i) (fun i => -round (v i))).trans_eq ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring
  · refine (distToIntVecSq_le_of_int v (fun i => -round (-v i))).trans_eq ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring

/-- Triangle inequality for `√(distToIntVecSq v)` under vector subtraction. -/
lemma sqrt_distToIntVecSq_sub_le {n : ℕ} (u v : Fin n → ℝ) :
    Real.sqrt (distToIntVecSq (fun i => u i - v i)) ≤
      Real.sqrt (distToIntVecSq u) + Real.sqrt (distToIntVecSq v) := by
  have hle : distToIntVecSq (fun i => u i - v i) ≤
      euclidNormSq (fun i => (u i - (round (u i) : ℝ)) - (v i - (round (v i) : ℝ))) := by
    refine (distToIntVecSq_le_of_int (fun i => u i - v i)
      (fun i => round (u i) - round (v i))).trans_eq ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring
  have hcs :
      (∑ i : Fin n, (u i - (round (u i) : ℝ)) * (v i - (round (v i) : ℝ))) ^ 2 ≤
        distToIntVecSq u * distToIntVecSq v := by
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => u i - (round (u i) : ℝ)) (fun i => v i - (round (v i) : ℝ))
  have hprod :
      -(∑ i : Fin n, (u i - (round (u i) : ℝ)) * (v i - (round (v i) : ℝ))) ≤
        Real.sqrt (distToIntVecSq u) * Real.sqrt (distToIntVecSq v) := by
    have hsq_r : (Real.sqrt (distToIntVecSq u) * Real.sqrt (distToIntVecSq v)) ^ 2 =
        distToIntVecSq u * distToIntVecSq v := by
      rw [mul_pow, Real.sq_sqrt (distToIntVecSq_nonneg u), Real.sq_sqrt (distToIntVecSq_nonneg v)]
    have hnn : 0 ≤ Real.sqrt (distToIntVecSq u) * Real.sqrt (distToIntVecSq v) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith [hcs, hsq_r, sq_nonneg (Real.sqrt (distToIntVecSq u) * Real.sqrt (distToIntVecSq v) +
      ∑ i : Fin n, (u i - (round (u i) : ℝ)) * (v i - (round (v i) : ℝ)))]
  have hexp :
      euclidNormSq (fun i => (u i - (round (u i) : ℝ)) - (v i - (round (v i) : ℝ))) =
        distToIntVecSq u + distToIntVecSq v -
          2 * ∑ i : Fin n, (u i - (round (u i) : ℝ)) * (v i - (round (v i) : ℝ)) := by
    unfold distToIntVecSq euclidNormSq
    have h1 : ∀ i : Fin n,
        ((u i - (round (u i) : ℝ)) - (v i - (round (v i) : ℝ))) ^ 2 =
        (u i - (round (u i) : ℝ)) ^ 2 + (v i - (round (v i) : ℝ)) ^ 2 -
          2 * ((u i - (round (u i) : ℝ)) * (v i - (round (v i) : ℝ))) := fun _ => by ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsq_bound :
      distToIntVecSq (fun i => u i - v i) ≤
        (Real.sqrt (distToIntVecSq u) + Real.sqrt (distToIntVecSq v)) ^ 2 := by
    rw [add_sq, Real.sq_sqrt (distToIntVecSq_nonneg u), Real.sq_sqrt (distToIntVecSq_nonneg v)]
    linarith
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hsq_bound⟩

/-- Real sinc function `fejerF x = ∫_{-1/2}^{1/2} cos(2π u x) du`. -/
noncomputable def fejerF (x : ℝ) : ℝ :=
  ∫ u in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), Real.cos (2 * Real.pi * u * x)

/-- Nonnegative Fejér / `sinc²` kernel `fejerK x = (fejerF x)²`. -/
noncomputable def fejerK (x : ℝ) : ℝ :=
  (fejerF x) ^ 2

lemma fejerK_nonneg (x : ℝ) : 0 ≤ fejerK x := sq_nonneg _

lemma fejerF_eq_integral_charE (x : ℝ) :
    (fejerF x : ℂ) = ∫ u in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), charE (u * x) := by
  have hre : (∫ u in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), charE (u * x)).re = fejerF x := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm]
    · simp only [Complex.reCLM_apply, charE_re]
      refine intervalIntegral.integral_congr fun u _ => ?_
      ring_nf
    · exact (continuous_charE.comp (continuous_id.mul continuous_const)).intervalIntegrable _ _
  have him : (∫ u in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), charE (u * x)).im = 0 := by
    rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm]
    · simp only [Complex.imCLM_apply, charE_im]
      have hodd :
          ∫ u in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), Real.sin (2 * Real.pi * (u * x)) =
            ∫ u in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), -Real.sin (2 * Real.pi * ((-u) * x)) := by
        refine intervalIntegral.integral_congr fun u _ => ?_
        rw [show 2 * Real.pi * (-u * x) = -(2 * Real.pi * (u * x)) by ring, Real.sin_neg, neg_neg]
      have hneg :
          ∫ u in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), Real.sin (2 * Real.pi * ((-u) * x)) =
            ∫ u in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), Real.sin (2 * Real.pi * (u * x)) := by
        have h := intervalIntegral.integral_comp_neg
          (f := fun u => Real.sin (2 * Real.pi * (u * x))) (a := -(1 / 2 : ℝ)) (b := 1 / 2)
        simpa using h
      rw [intervalIntegral.integral_neg, hneg] at hodd
      linarith
    · exact (continuous_charE.comp (continuous_id.mul continuous_const)).intervalIntegrable _ _
  exact Complex.ext (by rw [Complex.ofReal_re, hre]) (by rw [Complex.ofReal_im, him])

/-- Double-integral Fourier representation of `fejerK`:
`(fejerK x : ℂ) = ∫ u in (-1/2)..(1/2), ∫ v in (-1/2)..(1/2), charE ((u - v) * x)`. -/
lemma fejerK_eq_double_integral (x : ℝ) :
    (fejerK x : ℂ) =
      ∫ u in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
        ∫ v in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), charE ((u - v) * x) := by
  have hconj :
      (fejerF x : ℂ) = ∫ v in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), charE (-v * x) := by
    have h1 := congrArg star (fejerF_eq_integral_charE x)
    simp only [Complex.star_def, Complex.conj_ofReal] at h1
    rw [h1, ← Complex.conjCLE_apply]
    change Complex.conjCLE.toContinuousLinearMap
      (∫ u in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), charE (u * x)) = _
    rw [← Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm]
    · refine intervalIntegral.integral_congr fun v _ => ?_
      simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, ← Complex.star_def,
        ← charE_neg]
      congr 1; ring
    · exact (continuous_charE.comp (continuous_id.mul continuous_const)).intervalIntegrable _ _
  have hsq : (fejerK x : ℂ) = (fejerF x : ℂ) * (fejerF x : ℂ) := by
    unfold fejerK; push_cast; ring
  rw [hsq]
  nth_rw 1 [fejerF_eq_integral_charE x]
  rw [hconj]
  rw [← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun v _ => ?_
  rw [← charE_add]
  congr 1; ring

/-- On `|x| ≤ 1 / 2`, the Fejér/sinc² kernel satisfies `fejerK x ≥ 4 / π²`. -/
lemma fejerK_ge_on_half {x : ℝ} (hx : |x| ≤ 1 / 2) :
    4 / Real.pi ^ 2 ≤ fejerK x := by
  have hF_ge : 2 / Real.pi ≤ fejerF x := by
    by_cases hx0 : x = 0
    · subst hx0
      have h1 : fejerF 0 = 1 := by
        unfold fejerF
        simp
        norm_num
      rw [h1]
      have hpi : 2 < Real.pi := by linarith [Real.pi_gt_three]
      rw [div_le_one Real.pi_pos]
      exact hpi.le
    · have h2pix : 2 * Real.pi * x ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hx0
      have hcalc : fejerF x = Real.sin (Real.pi * x) / (Real.pi * x) := by
        unfold fejerF
        have hcomp := intervalIntegral.integral_comp_mul_right
          (f := Real.cos) (a := -(1 / 2 : ℝ)) (b := 1 / 2) (c := 2 * Real.pi * x) h2pix
        have hrewrite :
            ∫ u in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), Real.cos (2 * Real.pi * u * x) =
              ∫ u in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), Real.cos (u * (2 * Real.pi * x)) := by
          refine intervalIntegral.integral_congr fun u _ => by ring_nf
        rw [hrewrite, hcomp, integral_cos]
        have h1 : -(1 / 2 : ℝ) * (2 * Real.pi * x) = -(Real.pi * x) := by ring
        have h2 : (1 / 2 : ℝ) * (2 * Real.pi * x) = Real.pi * x := by ring
        rw [h1, h2, Real.sin_neg, smul_eq_mul]
        field_simp [Real.pi_ne_zero, hx0]
        ring
      rw [hcalc]
      have habs_eq : Real.sin (Real.pi * x) / (Real.pi * x) =
          Real.sin (Real.pi * |x|) / (Real.pi * |x|) := by
        by_cases hpos : 0 ≤ x
        · rw [abs_of_nonneg hpos]
        · push Not at hpos
          rw [abs_of_neg hpos, show Real.pi * -x = -(Real.pi * x) by ring, Real.sin_neg,
            neg_div_neg_eq]
      rw [habs_eq]
      have hθ_pos : 0 < Real.pi * |x| := mul_pos Real.pi_pos (abs_pos.mpr hx0)
      have hθ_le : Real.pi * |x| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
      have hj := Real.mul_le_sin hθ_pos.le hθ_le
      exact (le_div_iff₀ hθ_pos).mpr hj
  have hpi_pos : 0 ≤ 2 / Real.pi := by positivity
  unfold fejerK
  calc 4 / Real.pi ^ 2 = (2 / Real.pi) ^ 2 := by ring
    _ ≤ (fejerF x) ^ 2 := pow_le_pow_left₀ hpi_pos hF_ge 2

lemma fejerK_le_one (x : ℝ) : fejerK x ≤ 1 := by
  have hF : |fejerF x| ≤ 1 := by
    unfold fejerF
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun u => Real.cos (2 * Real.pi * u * x)) (a := -(1 / 2 : ℝ)) (b := 1 / 2)
      (C := 1) (fun u _ => Real.abs_cos_le_one _)
    rw [Real.norm_eq_abs] at h1
    have hlen : |(1 / 2 : ℝ) - -(1 / 2 : ℝ)| = 1 := by norm_num
    linarith
  unfold fejerK
  rw [← sq_abs]
  nlinarith [abs_nonneg (fejerF x)]

/-- Elementary Bochner Cauchy–Schwarz for real-scalar and complex-valued functions:
`‖∫ x, (f x : ℂ) * g x ∂μ‖ ≤ √(∫ x, (f x)² ∂μ) * √(∫ x, ‖g x‖² ∂μ)`. -/
lemma norm_integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {g : α → ℂ}
    (hf2 : Integrable (fun x => (f x) ^ 2) μ)
    (hg2 : Integrable (fun x => ‖g x‖ ^ 2) μ)
    (_hfg : Integrable (fun x => (f x : ℂ) * g x) μ)
    (hfg_norm : Integrable (fun x => |f x| * ‖g x‖) μ) :
    ‖∫ x, (f x : ℂ) * g x ∂μ‖ ≤
      Real.sqrt (∫ x, (f x) ^ 2 ∂μ) * Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) := by
  have hstep1 : ‖∫ x, (f x : ℂ) * g x ∂μ‖ ≤ ∫ x, |f x| * ‖g x‖ ∂μ := by
    calc ‖∫ x, (f x : ℂ) * g x ∂μ‖
        ≤ ∫ x, ‖(f x : ℂ) * g x‖ ∂μ := norm_integral_le_integral_norm _
      _ = ∫ x, |f x| * ‖g x‖ ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          dsimp only
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine hstep1.trans ?_
  set A : ℝ := ∫ x, (f x) ^ 2 ∂μ
  set B : ℝ := ∫ x, ‖g x‖ ^ 2 ∂μ
  set C : ℝ := ∫ x, |f x| * ‖g x‖ ∂μ
  have hA0 : 0 ≤ A := integral_nonneg fun x => sq_nonneg _
  have hB0 : 0 ≤ B := integral_nonneg fun x => sq_nonneg _
  have hC0 : 0 ≤ C := integral_nonneg fun x => mul_nonneg (abs_nonneg _) (norm_nonneg _)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := by
    intro t
    have hnn : 0 ≤ ∫ x, (t * |f x| - ‖g x‖) ^ 2 ∂μ :=
      integral_nonneg fun x => sq_nonneg _
    have hexp :
        (fun x => (t * |f x| - ‖g x‖) ^ 2) =
          (fun x => t ^ 2 * (f x) ^ 2 - 2 * t * (|f x| * ‖g x‖) + ‖g x‖ ^ 2) := by
      funext x; rw [sub_sq, mul_pow, sq_abs]; ring
    have hnn' : 0 ≤ ∫ x, (t ^ 2 * (f x) ^ 2 - 2 * t * (|f x| * ‖g x‖) + ‖g x‖ ^ 2) ∂μ := by
      simpa only [hexp] using hnn
    have hstep :
        (∫ x, (t ^ 2 * (f x) ^ 2 - 2 * t * (|f x| * ‖g x‖) + ‖g x‖ ^ 2) ∂μ) =
          t ^ 2 * A - 2 * t * C + B := by
      have hsub_int : Integrable (fun x => t ^ 2 * (f x) ^ 2 - 2 * t * (|f x| * ‖g x‖)) μ :=
        (hf2.const_mul (t ^ 2)).sub (hfg_norm.const_mul (2 * t))
      rw [integral_add hsub_int hg2,
        integral_sub (hf2.const_mul (t ^ 2)) (hfg_norm.const_mul (2 * t)),
        integral_const_mul, integral_const_mul]
    linarith
  have hCsq : C ^ 2 ≤ A * B := by
    by_cases hApos : A = 0
    · by_contra hgt
      push Not at hgt
      have hCpos : 0 < C := by
        rw [hApos, zero_mul] at hgt
        nlinarith [sq_nonneg C]
      have h := hquad ((B + 1) / (2 * C))
      rw [hApos, mul_zero, zero_sub] at h
      have hsimp : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by field_simp [hCpos.ne']
      linarith
    · have hAgt : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hApos)
      have h := hquad (C / A)
      have hsimp : (C / A) ^ 2 * A - 2 * (C / A) * C + B = B - C ^ 2 / A := by
        field_simp [hAgt.ne']; ring
      rw [hsimp] at h
      have hle : C ^ 2 / A ≤ B := by linarith
      rw [mul_comm]
      exact (div_le_iff₀ hAgt).mp hle
  have hsq_eq : (Real.sqrt A * Real.sqrt B) ^ 2 = A * B := by
    rw [mul_pow, Real.sq_sqrt hA0, Real.sq_sqrt hB0]
  have hrhs0 : 0 ≤ Real.sqrt A * Real.sqrt B := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith [sq_nonneg (Real.sqrt A * Real.sqrt B - C)]

end KrishnapurSarkarAnticoncentration
