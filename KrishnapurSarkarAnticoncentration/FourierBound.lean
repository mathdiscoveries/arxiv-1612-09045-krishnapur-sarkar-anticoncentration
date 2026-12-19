/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KrishnapurSarkarAnticoncentration.Defs
public import KrishnapurSarkarAnticoncentration.BasicBounds
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Characteristic-Function Second-Moment Bound (Equation (C))

Proves the key weighted Fourier estimate for any probability measure `μ` on `ℝ`
with zero mean and finite second moment `σ² = ∫ x² ∂μ`:
1. Centering + Cauchy–Schwarz:
   `‖∫ x, (x : ℂ) * charE (s * x) ∂μ‖ ≤ √(∫ x², ∂μ) * √(1 - ‖∫ charE (s * x) ∂μ‖²)`.
2. Weighted product expansion (Equation (C)):
   for unit vectors `a, v : Fin n → ℝ` (`∑ aᵢ² = ∑ vᵢ² = 1`) and `t : ℝ`, setting
   `φⱼ = ∫ charE (t * aⱼ * x) ∂μ`, `uⱼ = 1 - ‖φⱼ‖²`, and `U = ∑ uⱼ`,
   `‖∫ x, ((1 + (v · x)² : ℝ) : ℂ) * charE (t * (a · x)) ∂(Measure.pi μ)‖
      ≤ (1 + 5 * Real.exp 1 * σ²) * Real.exp (-U / 4)`.
-/

@[expose] public section

open scoped Real MeasureTheory
open MeasureTheory

namespace KrishnapurSarkarAnticoncentration

/-- Characteristic function `φ(s) = ∫ x, e(s x) ∂μ`. -/
noncomputable def charFunReal (μ : Measure ℝ) (s : ℝ) : ℂ :=
  ∫ x : ℝ, charE (s * x) ∂μ

lemma integrable_charE_mul (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) :
    Integrable (fun x : ℝ => charE (s * x)) μ := by
  refine Integrable.of_bound
    (continuous_charE.comp (continuous_const.mul continuous_id)).aestronglyMeasurable 1 ?_
  exact Filter.Eventually.of_forall fun x => by simp [charE_norm]

lemma norm_charFunReal_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) :
    ‖charFunReal μ s‖ ≤ 1 := by
  unfold charFunReal
  calc ‖∫ x : ℝ, charE (s * x) ∂μ‖
      ≤ ∫ x : ℝ, ‖charE (s * x)‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ _ : ℝ, (1 : ℝ) ∂μ := by simp [charE_norm]
    _ = 1 := by simp

lemma one_sub_norm_sq_charFunReal_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) :
    0 ≤ 1 - ‖charFunReal μ s‖ ^ 2 := by
  have h1 := norm_charFunReal_le_one μ s
  have h0 : 0 ≤ ‖charFunReal μ s‖ := norm_nonneg _
  nlinarith

lemma one_sub_norm_sq_charFunReal_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) :
    1 - ‖charFunReal μ s‖ ^ 2 ≤ 1 := by
  linarith [sq_nonneg ‖charFunReal μ s‖]

lemma norm_charFunReal_le_exp (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) :
    ‖charFunReal μ s‖ ≤ Real.exp (-(1 - ‖charFunReal μ s‖ ^ 2) / 2) :=
  le_exp_neg_one_sub_sq_div_two (norm_nonneg _) (norm_charFunReal_le_one μ s)

/-- Symmetrization identity: `1 - ‖φ(s)‖² = ∫ (1 - cos(2π s (p.1 - p.2))) ∂(μ.prod μ)`. -/
lemma one_sub_norm_sq_charFun_eq_prod_cos (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) :
    1 - ‖charFunReal μ s‖ ^ 2 =
      ∫ p : ℝ × ℝ, (1 - Real.cos (2 * Real.pi * s * (p.1 - p.2))) ∂(μ.prod μ) := by
  have hconj : star (charFunReal μ s) = ∫ y : ℝ, charE (-(s * y)) ∂μ := by
    unfold charFunReal
    rw [Complex.star_def, ← Complex.conjCLE_apply]
    change Complex.conjCLE.toContinuousLinearMap (∫ x : ℝ, charE (s * x) ∂μ) = _
    rw [← Complex.conjCLE.toContinuousLinearMap.integral_comp_comm (integrable_charE_mul μ s)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, ← Complex.star_def,
      ← charE_neg]
  have hnorm_sq : (‖charFunReal μ s‖ ^ 2 : ℝ) =
      ∫ p : ℝ × ℝ, Real.cos (2 * Real.pi * s * (p.1 - p.2)) ∂(μ.prod μ) := by
    have hmul :
        charFunReal μ s * star (charFunReal μ s) =
          ∫ p : ℝ × ℝ, charE (s * (p.1 - p.2)) ∂(μ.prod μ) := by
      rw [hconj]
      unfold charFunReal
      rw [← integral_prod_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      dsimp only
      rw [← charE_add]; congr 1; ring
    have hint_e : Integrable (fun p : ℝ × ℝ => charE (s * (p.1 - p.2))) (μ.prod μ) := by
      refine Integrable.of_bound
        (continuous_charE.comp (continuous_const.mul (continuous_fst.sub continuous_snd))).aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun p => by simp [charE_norm])
    have hre := congrArg Complex.re hmul
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq] at hre
    rw [hre, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_e]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp only [Complex.reCLM_apply, charE_re]
    congr 1; ring
  have hint_cos : Integrable (fun p : ℝ × ℝ => Real.cos (2 * Real.pi * s * (p.1 - p.2))) (μ.prod μ) := by
    refine Integrable.of_bound
      (Real.continuous_cos.comp (continuous_const.mul (continuous_fst.sub continuous_snd))).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun p => by simp [Real.abs_cos_le_one])
  rw [integral_sub (integrable_const _) hint_cos, integral_const, probReal_univ,
    one_smul, hnorm_sq]

/-- `∫ x, ‖e(s x) - φ(s)‖² ∂μ = 1 - ‖φ(s)‖²`. -/
lemma integral_norm_sq_charE_sub_charFun (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) :
    ∫ x : ℝ, ‖charE (s * x) - charFunReal μ s‖ ^ 2 ∂μ = 1 - ‖charFunReal μ s‖ ^ 2 := by
  set φ : ℂ := charFunReal μ s
  have hpt : ∀ x : ℝ,
      ‖charE (s * x) - φ‖ ^ 2 =
        1 + ‖φ‖ ^ 2 - 2 * ((charE (s * x) * star φ).re) := by
    intro x
    rw [Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm, ← Complex.sq_norm, charE_norm,
      one_pow, Complex.star_def]
  simp_rw [hpt]
  have hint_prod : Integrable (fun x : ℝ => (charE (s * x) * star φ).re) μ :=
    Complex.reCLM.integrable_comp ((integrable_charE_mul μ s).mul_const (star φ))
  rw [integral_sub (integrable_const _) (hint_prod.const_mul 2), integral_const, integral_const_mul]
  have hre_int :
      ∫ x : ℝ, (charE (s * x) * star φ).re ∂μ = ‖φ‖ ^ 2 := by
    simp_rw [← Complex.reCLM_apply]
    rw [Complex.reCLM.integral_comp_comm ((integrable_charE_mul μ s).mul_const (star φ)),
      integral_mul_const]
    change (φ * star φ).re = ‖φ‖ ^ 2
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hre_int]
  simp only [probReal_univ, one_smul]
  ring

/-- Sharp centering + Cauchy–Schwarz derivative bound:
`‖∫ x, (x : ℂ) * e(s x) ∂μ‖ ≤ √(∫ x² ∂μ) * √(1 - ‖φ(s)‖²)`. -/
lemma norm_integral_mul_charE_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h2 : HasFiniteSecondMoment μ) (h0 : HasZeroMean μ) (s : ℝ) :
    ‖∫ x : ℝ, (x : ℂ) * charE (s * x) ∂μ‖ ≤
      Real.sqrt (∫ x : ℝ, x ^ 2 ∂μ) * Real.sqrt (1 - ‖charFunReal μ s‖ ^ 2) := by
  set φ : ℂ := charFunReal μ s
  have hint_x : Integrable (fun x : ℝ => (x : ℂ)) μ := Complex.ofRealCLM.integrable_comp h0.1
  have hint_x_e : Integrable (fun x : ℝ => (x : ℂ) * charE (s * x)) μ := by
    refine Integrable.mono' h0.1.norm
      (hint_x.aestronglyMeasurable.mul
        (continuous_charE.comp (continuous_const.mul continuous_id)).aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall fun x => by
      simp [charE_norm, Complex.norm_real]
  have hint_x_sub : Integrable (fun x : ℝ => (x : ℂ) * (charE (s * x) - φ)) μ := by
    have : (fun x : ℝ => (x : ℂ) * (charE (s * x) - φ)) =
        (fun x : ℝ => (x : ℂ) * charE (s * x) - (x : ℂ) * φ) := by
      funext x; ring
    rw [this]
    exact hint_x_e.sub (hint_x.mul_const φ)
  have hcenter :
      ∫ x : ℝ, (x : ℂ) * charE (s * x) ∂μ =
        ∫ x : ℝ, (x : ℂ) * (charE (s * x) - φ) ∂μ := by
    have hsplit :
        ∫ x : ℝ, (x : ℂ) * (charE (s * x) - φ) ∂μ =
          (∫ x : ℝ, (x : ℂ) * charE (s * x) ∂μ) - (∫ x : ℝ, (x : ℂ) ∂μ) * φ := by
      have : (fun x : ℝ => (x : ℂ) * (charE (s * x) - φ)) =
          (fun x : ℝ => (x : ℂ) * charE (s * x) - (x : ℂ) * φ) := by funext x; ring
      rw [this, integral_sub hint_x_e (hint_x.mul_const φ), integral_mul_const]
    have hzero : ∫ x : ℝ, (x : ℂ) ∂μ = 0 := by
      change ∫ x : ℝ, Complex.ofRealCLM x ∂μ = 0
      rw [Complex.ofRealCLM.integral_comp_comm h0.1, h0.2, map_zero]
    rw [hsplit, hzero, zero_mul, sub_zero]
  rw [hcenter]
  have hg2 : Integrable (fun x : ℝ => ‖charE (s * x) - φ‖ ^ 2) μ := by
    refine Integrable.of_bound
      (((continuous_charE.comp (continuous_const.mul continuous_id)).sub continuous_const).norm.pow 2).aestronglyMeasurable
      4 ?_
    exact Filter.Eventually.of_forall fun x => by
      have h1 : ‖charE (s * x) - φ‖ ≤ 2 := by
        calc ‖charE (s * x) - φ‖ ≤ ‖charE (s * x)‖ + ‖φ‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add (by rw [charE_norm]) (norm_charFunReal_le_one μ s)
          _ = 2 := by norm_num
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [norm_nonneg (charE (s * x) - φ)]
  have hfg_norm : Integrable (fun x : ℝ => |x| * ‖charE (s * x) - φ‖) μ := by
    refine Integrable.mono' (h0.1.norm.const_mul 2)
      (continuous_abs.aestronglyMeasurable.mul
        ((continuous_charE.comp (continuous_const.mul continuous_id)).sub continuous_const).norm.aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall fun x => by
      have h1 : ‖charE (s * x) - φ‖ ≤ 2 := by
        calc ‖charE (s * x) - φ‖ ≤ ‖charE (s * x)‖ + ‖φ‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add (by rw [charE_norm]) (norm_charFunReal_le_one μ s)
          _ = 2 := by norm_num
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _)),
        Real.norm_eq_abs]
      nlinarith [abs_nonneg x]
  have hcs := norm_integral_mul_le_sqrt_mul_sqrt h2 hg2 hint_x_sub hfg_norm
  rwa [integral_norm_sq_charE_sub_charFun μ s] at hcs

/-- Integrability of `((x i : ℂ) * (x j : ℂ)) * charE (t * dotProd a x)` on `Measure.pi μ`. -/
lemma integrable_coord_mul_charE (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h2 : HasFiniteSecondMoment μ) (h0 : HasZeroMean μ)
    {n : ℕ} (a : Fin n → ℝ) (t : ℝ) (i j : Fin n) :
    Integrable (fun x : Fin n → ℝ => ((x i * x j : ℝ) : ℂ) * charE (t * dotProd a x))
      (Measure.pi (fun _ : Fin n => μ)) := by
  have hprod :
      (fun x : Fin n → ℝ => ((x i * x j : ℝ) : ℂ) * charE (t * dotProd a x)) =
        fun x => ∏ k : Fin n,
          (if k = i then (x k : ℂ) else 1) * (if k = j then (x k : ℂ) else 1) *
            charE (t * a k * x k) := by
    funext x
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq',
      Finset.prod_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    have hdot : t * dotProd a x = ∑ k : Fin n, t * a k * x k := by
      unfold dotProd
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hdot, charE_finset_sum]
    push_cast
    ring
  rw [hprod]
  refine Integrable.fintype_prod
    (f := fun (k : Fin n) (y : ℝ) => (if k = i then (y : ℂ) else 1) * (if k = j then (y : ℂ) else 1) *
      charE (t * a k * y)) fun k => ?_
  by_cases hki : k = i
  · subst hki
    by_cases hkj : k = j
    · subst hkj
      simp only [↓reduceIte]
      refine Integrable.mono' h2
        (((Complex.continuous_ofReal.mul Complex.continuous_ofReal).mul
          (continuous_charE.comp (continuous_const.mul continuous_id))) :
          Continuous (fun y : ℝ => (y : ℂ) * (y : ℂ) * charE (t * a k * y))).aestronglyMeasurable ?_
      exact Filter.Eventually.of_forall fun y => le_of_eq (by
        rw [norm_mul, norm_mul, charE_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, ← sq, sq_abs])
    · simp only [↓reduceIte, hkj, mul_one]
      refine Integrable.mono' h0.1.norm
        ((Complex.continuous_ofReal.mul
          (continuous_charE.comp (continuous_const.mul continuous_id))) :
          Continuous (fun y : ℝ => (y : ℂ) * charE (t * a k * y))).aestronglyMeasurable ?_
      exact Filter.Eventually.of_forall fun y => le_of_eq (by
        rw [norm_mul, charE_norm, mul_one, Complex.norm_real])
  · by_cases hkj : k = j
    · subst hkj
      simp only [hki, ↓reduceIte, one_mul]
      refine Integrable.mono' h0.1.norm
        ((Complex.continuous_ofReal.mul
          (continuous_charE.comp (continuous_const.mul continuous_id))) :
          Continuous (fun y : ℝ => (y : ℂ) * charE (t * a k * y))).aestronglyMeasurable ?_
      exact Filter.Eventually.of_forall fun y => le_of_eq (by
        rw [norm_mul, charE_norm, mul_one, Complex.norm_real])
    · simp only [hki, hkj, ↓reduceIte, one_mul]
      exact integrable_charE_mul μ (t * a k)

/-- Integrability of `((1 + (dotProd v x)²) : ℂ) * charE (t * dotProd a x)` on `Measure.pi μ`. -/
lemma integrable_weighted_charE (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h2 : HasFiniteSecondMoment μ) (h0 : HasZeroMean μ)
    {n : ℕ} (a v : Fin n → ℝ) (t : ℝ) :
    Integrable (fun x : Fin n → ℝ =>
      (((1 + (dotProd v x) ^ 2 : ℝ) : ℂ) * charE (t * dotProd a x)))
      (Measure.pi (fun _ : Fin n => μ)) := by
  have hexp :
      (fun x : Fin n → ℝ => (((1 + (dotProd v x) ^ 2 : ℝ) : ℂ) * charE (t * dotProd a x))) =
        (fun x => charE (t * dotProd a x) +
          ∑ i : Fin n, ∑ j : Fin n,
            ((v i * v j : ℝ) : ℂ) * (((x i * x j : ℝ) : ℂ) * charE (t * dotProd a x))) := by
    funext x
    have hsq : (dotProd v x) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, (v i * v j) * (x i * x j) := by
      unfold dotProd
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hsq]
    push_cast
    rw [add_mul, one_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hexp]
  have h1 : Integrable (fun x : Fin n → ℝ => charE (t * dotProd a x))
      (Measure.pi (fun _ : Fin n => μ)) := by
    have hprod : (fun x : Fin n → ℝ => charE (t * dotProd a x)) =
        fun x => ∏ k : Fin n, charE (t * a k * x k) := by
      funext x
      have hdot : t * dotProd a x = ∑ k : Fin n, t * a k * x k := by
        unfold dotProd; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [hdot, charE_finset_sum]
    rw [hprod]
    exact Integrable.fintype_prod fun k => integrable_charE_mul μ (t * a k)
  refine h1.add (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_)
  exact (integrable_coord_mul_charE μ h2 h0 a t i j).const_mul _

/-- Equation (C) of `evidence/proof.md`:
For any probability measure `μ` with zero mean and finite second moment `σ² = ∫ x² ∂μ`,
unit vectors `a, v : Fin n → ℝ`, and `t : ℝ`,
`‖E[(1 + (v·X)²) e(t (a·X))]‖ ≤ (1 + 5 * exp 1 * σ²) * exp (-U / 4)`,
where `U = ∑ j, (1 - ‖φ(t a_j)‖²)`. -/
theorem weighted_charFun_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h2 : HasFiniteSecondMoment μ) (h0 : HasZeroMean μ)
    {n : ℕ} (a v : Fin n → ℝ) (hv : euclidNormSq v = 1) (t : ℝ) :
    ‖∫ x : Fin n → ℝ,
        (((1 + (dotProd v x) ^ 2 : ℝ) : ℂ) * charE (t * dotProd a x))
        ∂(Measure.pi (fun _ : Fin n => μ))‖ ≤
      (1 + 5 * Real.exp 1 * (∫ y : ℝ, y ^ 2 ∂μ)) *
        Real.exp (-(∑ j : Fin n, (1 - ‖charFunReal μ (t * a j)‖ ^ 2)) / 4) := by
  set σsq : ℝ := ∫ y : ℝ, y ^ 2 ∂μ
  have hσ0 : 0 ≤ σsq := integral_nonneg fun y => sq_nonneg y
  set u : Fin n → ℝ := fun j => 1 - ‖charFunReal μ (t * a j)‖ ^ 2
  set U : ℝ := ∑ j : Fin n, u j
  have hu0 : ∀ j, 0 ≤ u j := fun j => one_sub_norm_sq_charFunReal_nonneg μ (t * a j)
  have hu1 : ∀ j, u j ≤ 1 := fun j => one_sub_norm_sq_charFunReal_le_one μ (t * a j)
  have hU0 : 0 ≤ U := Finset.sum_nonneg fun j _ => hu0 j
  have hφ_exp : ∀ j, ‖charFunReal μ (t * a j)‖ ≤ Real.exp (-u j / 2) :=
    fun j => norm_charFunReal_le_exp μ (t * a j)
  -- Product bound over any subset `s ⊆ univ`
  have hprod_bound : ∀ s : Finset (Fin n),
      ‖∏ k ∈ s, charFunReal μ (t * a k)‖ ≤ Real.exp (-(∑ k ∈ s, u k) / 2) := by
    intro s
    rw [norm_prod]
    calc ∏ k ∈ s, ‖charFunReal μ (t * a k)‖
        ≤ ∏ k ∈ s, Real.exp (-u k / 2) :=
          Finset.prod_le_prod₀ (fun k _ => norm_nonneg _) (fun k _ => hφ_exp k)
      _ = Real.exp (∑ k ∈ s, (-u k / 2)) := (Real.exp_sum s _).symm
      _ = Real.exp (-(∑ k ∈ s, u k) / 2) := by
          congr 1; rw [← Finset.sum_div, Finset.sum_neg_distrib]
  -- Expand the integral into the unweighted term + ∑_{i, j} v_i v_j I_{i,j}
  have hexp :
      ∫ x : Fin n → ℝ, (((1 + (dotProd v x) ^ 2 : ℝ) : ℂ) * charE (t * dotProd a x))
          ∂(Measure.pi (fun _ : Fin n => μ)) =
        (∏ k : Fin n, charFunReal μ (t * a k)) +
          ∑ i : Fin n, ∑ j : Fin n,
            ((v i * v j : ℝ) : ℂ) *
              ∫ x : Fin n → ℝ, ((x i * x j : ℝ) : ℂ) * charE (t * dotProd a x)
                ∂(Measure.pi (fun _ : Fin n => μ)) := by
    have hpt :
        (fun x : Fin n → ℝ => (((1 + (dotProd v x) ^ 2 : ℝ) : ℂ) * charE (t * dotProd a x))) =
          (fun x => charE (t * dotProd a x) +
            ∑ i : Fin n, ∑ j : Fin n,
              ((v i * v j : ℝ) : ℂ) * (((x i * x j : ℝ) : ℂ) * charE (t * dotProd a x))) := by
      funext x
      have hsq : (dotProd v x) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, (v i * v j) * (x i * x j) := by
        unfold dotProd
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hsq]; push_cast; rw [add_mul, one_mul, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
    have h1_int : Integrable (fun x : Fin n → ℝ => charE (t * dotProd a x))
        (Measure.pi (fun _ : Fin n => μ)) := by
      have hprod : (fun x : Fin n → ℝ => charE (t * dotProd a x)) =
          fun x => ∏ k : Fin n, charE (t * a k * x k) := by
        funext x
        have hdot : t * dotProd a x = ∑ k : Fin n, t * a k * x k := by
          unfold dotProd; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [hdot, charE_finset_sum]
      rw [hprod]
      exact Integrable.fintype_prod fun k => integrable_charE_mul μ (t * a k)
    have h2_int : ∀ i j : Fin n,
        Integrable (fun x : Fin n → ℝ =>
          ((v i * v j : ℝ) : ℂ) * (((x i * x j : ℝ) : ℂ) * charE (t * dotProd a x)))
          (Measure.pi (fun _ : Fin n => μ)) :=
      fun i j => (integrable_coord_mul_charE μ h2 h0 a t i j).const_mul _
    rw [hpt, integral_add h1_int
      (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h2_int i j)]
    congr 1
    · have hprod : (fun x : Fin n → ℝ => charE (t * dotProd a x)) =
          fun x => ∏ k : Fin n, charE (t * a k * x k) := by
        funext x
        have hdot : t * dotProd a x = ∑ k : Fin n, t * a k * x k := by
          unfold dotProd; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [hdot, charE_finset_sum]
      rw [hprod, integral_fintype_prod_eq_prod (E := fun _ => ℝ) (fun k y => charE (t * a k * y))]
      rfl
    · rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h2_int i j]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => h2_int i j]
      refine Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  -- Diagonal bound (`i = j`)
  have hdiag_bound : ∀ i : Fin n,
      ‖∫ x : Fin n → ℝ, ((x i * x i : ℝ) : ℂ) * charE (t * dotProd a x)
          ∂(Measure.pi (fun _ : Fin n => μ))‖ ≤
        σsq * Real.exp ((1 - U) / 2) := by
    intro i
    have hprod :
        (fun x : Fin n → ℝ => ((x i * x i : ℝ) : ℂ) * charE (t * dotProd a x)) =
          fun x => ∏ k : Fin n,
            (if k = i then ((x k ^ 2 : ℝ) : ℂ) * charE (t * a k * x k) else charE (t * a k * x k)) := by
      funext x
      have hdot : t * dotProd a x = ∑ k : Fin n, t * a k * x k := by
        unfold dotProd; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      let F : Fin n → ℂ := fun k =>
        if k = i then ((x k ^ 2 : ℝ) : ℂ) * charE (t * a k * x k) else charE (t * a k * x k)
      change ((x i * x i : ℝ) : ℂ) * charE (t * dotProd a x) = ∏ k : Fin n, F k
      rw [hdot, charE_finset_sum,
        ← Finset.mul_prod_erase Finset.univ (fun k => charE (t * a k * x k)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ F (Finset.mem_univ i)]
      have hrest :
          ∏ k ∈ Finset.univ.erase i, F k =
            ∏ k ∈ Finset.univ.erase i, charE (t * a k * x k) := by
        refine Finset.prod_congr rfl fun k hk => ?_
        simp only [F, (Finset.mem_erase.mp hk).1, ↓reduceIte]
      rw [hrest]
      simp only [F, ↓reduceIte]
      push_cast; ring
    rw [hprod,
      integral_fintype_prod_eq_prod (E := fun _ => ℝ)
        (fun k y => if k = i then ((y ^ 2 : ℝ) : ℂ) * charE (t * a k * y) else charE (t * a k * y)),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), norm_mul]
    simp only [↓reduceIte]
    have hrest :
        ∏ k ∈ Finset.univ.erase i,
            ∫ y : ℝ, (if k = i then ((y ^ 2 : ℝ) : ℂ) * charE (t * a k * y) else charE (t * a k * y)) ∂μ =
          ∏ k ∈ Finset.univ.erase i, charFunReal μ (t * a k) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      simp only [(Finset.mem_erase.mp hk).1, ↓reduceIte]; rfl
    rw [hrest]
    have hi_bd : ‖∫ y : ℝ, ((y ^ 2 : ℝ) : ℂ) * charE (t * a i * y) ∂μ‖ ≤ σsq := by
      calc ‖∫ y : ℝ, ((y ^ 2 : ℝ) : ℂ) * charE (t * a i * y) ∂μ‖
          ≤ ∫ y : ℝ, ‖((y ^ 2 : ℝ) : ℂ) * charE (t * a i * y)‖ ∂μ := norm_integral_le_integral_norm _
        _ = σsq := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
            dsimp only
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg y),
              charE_norm, mul_one]
    have hrem_bd : ‖∏ k ∈ Finset.univ.erase i, charFunReal μ (t * a k)‖ ≤
        Real.exp ((1 - U) / 2) := by
      refine (hprod_bound (Finset.univ.erase i)).trans (Real.exp_le_exp.mpr ?_)
      have hsum : u i + ∑ k ∈ Finset.univ.erase i, u k = U :=
        Finset.add_sum_erase Finset.univ u (Finset.mem_univ i)
      have hui := hu1 i
      linarith
    exact mul_le_mul hi_bd hrem_bd (norm_nonneg _) hσ0
  -- Off-diagonal bound (`i ≠ j`)
  have hoff_bound : ∀ i j : Fin n, i ≠ j →
      ‖∫ x : Fin n → ℝ, ((x i * x j : ℝ) : ℂ) * charE (t * dotProd a x)
          ∂(Measure.pi (fun _ : Fin n => μ))‖ ≤
        σsq * Real.exp (1 - U / 2) * (Real.sqrt (u i) * Real.sqrt (u j)) := by
    intro i j hij
    have hprod :
        (fun x : Fin n → ℝ => ((x i * x j : ℝ) : ℂ) * charE (t * dotProd a x)) =
          fun x => ∏ k : Fin n,
            (if k = i then (x k : ℂ) * charE (t * a k * x k)
             else if k = j then (x k : ℂ) * charE (t * a k * x k)
             else charE (t * a k * x k)) := by
      funext x
      have hdot : t * dotProd a x = ∑ k : Fin n, t * a k * x k := by
        unfold dotProd; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [hdot, charE_finset_sum]
      have hj_er : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      let F : Fin n → ℂ := fun k =>
        if k = i then (x k : ℂ) * charE (t * a k * x k)
        else if k = j then (x k : ℂ) * charE (t * a k * x k)
        else charE (t * a k * x k)
      change ((x i * x j : ℝ) : ℂ) * (∏ k : Fin n, charE (t * a k * x k)) = ∏ k : Fin n, F k
      rw [← Finset.mul_prod_erase Finset.univ (fun k => charE (t * a k * x k)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => charE (t * a k * x k)) hj_er,
        ← Finset.mul_prod_erase Finset.univ F (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) F hj_er]
      have hrest :
          ∏ k ∈ (Finset.univ.erase i).erase j, F k =
            ∏ k ∈ (Finset.univ.erase i).erase j, charE (t * a k * x k) := by
        refine Finset.prod_congr rfl fun k hk => ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
        simp only [F, hki, hkj, ↓reduceIte]
      rw [hrest]
      simp only [F, ↓reduceIte, hij.symm]
      push_cast; ring
    rw [hprod,
      integral_fintype_prod_eq_prod (E := fun _ => ℝ)
        (fun k y => if k = i then (y : ℂ) * charE (t * a k * y)
          else if k = j then (y : ℂ) * charE (t * a k * y)
          else charE (t * a k * y))]
    have hj_er : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_er, norm_mul, norm_mul]
    simp only [↓reduceIte, hij.symm]
    have hrest :
        ∏ k ∈ (Finset.univ.erase i).erase j,
            ∫ y : ℝ, (if k = i then (y : ℂ) * charE (t * a k * y)
              else if k = j then (y : ℂ) * charE (t * a k * y)
              else charE (t * a k * y)) ∂μ =
          ∏ k ∈ (Finset.univ.erase i).erase j, charFunReal μ (t * a k) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
      simp only [hki, hkj, ↓reduceIte]; rfl
    rw [hrest]
    have hi_bd := norm_integral_mul_charE_le μ h2 h0 (t * a i)
    have hj_bd := norm_integral_mul_charE_le μ h2 h0 (t * a j)
    have hrem_bd : ‖∏ k ∈ (Finset.univ.erase i).erase j, charFunReal μ (t * a k)‖ ≤
        Real.exp (1 - U / 2) := by
      refine (hprod_bound ((Finset.univ.erase i).erase j)).trans (Real.exp_le_exp.mpr ?_)
      have hsum1 : u i + ∑ k ∈ Finset.univ.erase i, u k = U :=
        Finset.add_sum_erase Finset.univ u (Finset.mem_univ i)
      have hsum2 : u j + ∑ k ∈ (Finset.univ.erase i).erase j, u k = ∑ k ∈ Finset.univ.erase i, u k :=
        Finset.add_sum_erase (Finset.univ.erase i) u hj_er
      have hui := hu1 i
      have huj := hu1 j
      linarith
    have h12 :
        ‖∫ y : ℝ, (y : ℂ) * charE (t * a i * y) ∂μ‖ *
          (‖∫ y : ℝ, (y : ℂ) * charE (t * a j * y) ∂μ‖ *
            ‖∏ k ∈ (Finset.univ.erase i).erase j, charFunReal μ (t * a k)‖) ≤
        (Real.sqrt σsq * Real.sqrt (u i)) *
          ((Real.sqrt σsq * Real.sqrt (u j)) * Real.exp (1 - U / 2)) := by
      refine mul_le_mul hi_bd ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      exact mul_le_mul hj_bd hrem_bd (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    refine h12.trans_eq ?_
    have hsq : Real.sqrt σsq * Real.sqrt σsq = σsq := Real.mul_self_sqrt hσ0
    calc (Real.sqrt σsq * Real.sqrt (u i)) * ((Real.sqrt σsq * Real.sqrt (u j)) * Real.exp (1 - U / 2))
        = (Real.sqrt σsq * Real.sqrt σsq) * Real.exp (1 - U / 2) * (Real.sqrt (u i) * Real.sqrt (u j)) := by ring
      _ = σsq * Real.exp (1 - U / 2) * (Real.sqrt (u i) * Real.sqrt (u j)) := by rw [hsq]
  -- Combine unweighted, diagonal, and off-diagonal sums
  rw [hexp]
  have hterm0 : ‖∏ k : Fin n, charFunReal μ (t * a k)‖ ≤ Real.exp (-U / 4) := by
    refine (hprod_bound Finset.univ).trans (Real.exp_le_exp.mpr ?_)
    linarith
  have hsum_bd :
      ‖∑ i : Fin n, ∑ j : Fin n,
          ((v i * v j : ℝ) : ℂ) *
            ∫ x : Fin n → ℝ, ((x i * x j : ℝ) : ℂ) * charE (t * dotProd a x)
              ∂(Measure.pi (fun _ : Fin n => μ))‖ ≤
        σsq * Real.exp ((1 - U) / 2) + σsq * Real.exp (1 - U / 2) * U := by
    calc ‖∑ i : Fin n, ∑ j : Fin n, _‖
        ≤ ∑ i : Fin n, ‖∑ j : Fin n, _‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n,
            |v i| * |v j| *
              ‖∫ x : Fin n → ℝ, ((x i * x j : ℝ) : ℂ) * charE (t * dotProd a x)
                ∂(Measure.pi (fun _ : Fin n => μ))‖ := by
          refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      _ ≤ ∑ i : Fin n, ∑ j : Fin n,
            ((if i = j then (v i) ^ 2 * (σsq * Real.exp ((1 - U) / 2)) else 0) +
              (|v i| * Real.sqrt (u i)) * (|v j| * Real.sqrt (u j)) * (σsq * Real.exp (1 - U / 2))) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          by_cases hij : i = j
          · subst hij
            simp only [↓reduceIte]
            have hnn : 0 ≤ (|v i| * Real.sqrt (u i)) * (|v i| * Real.sqrt (u i)) *
                (σsq * Real.exp (1 - U / 2)) := by positivity
            have h1 : |v i| * |v i| *
                ‖∫ x : Fin n → ℝ, ((x i * x i : ℝ) : ℂ) * charE (t * dotProd a x)
                  ∂(Measure.pi (fun _ : Fin n => μ))‖ ≤
                (v i) ^ 2 * (σsq * Real.exp ((1 - U) / 2)) := by
              rw [← sq, sq_abs]
              exact mul_le_mul_of_nonneg_left (hdiag_bound i) (sq_nonneg _)
            linarith
          · simp only [hij, ↓reduceIte, zero_add]
            have h1 := mul_le_mul_of_nonneg_left (hoff_bound i j hij)
              (mul_nonneg (abs_nonneg (v i)) (abs_nonneg (v j)))
            refine h1.trans_eq ?_
            ring
      _ = (∑ i : Fin n, (v i) ^ 2 * (σsq * Real.exp ((1 - U) / 2))) +
            (∑ i : Fin n, |v i| * Real.sqrt (u i)) ^ 2 * (σsq * Real.exp (1 - U / 2)) := by
          simp_rw [Finset.sum_add_distrib]
          congr 1
          · refine Finset.sum_congr rfl fun i _ => by simp
          · rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]
      _ ≤ σsq * Real.exp ((1 - U) / 2) + σsq * Real.exp (1 - U / 2) * U := by
          have hdiag_eq :
              ∑ i : Fin n, (v i) ^ 2 * (σsq * Real.exp ((1 - U) / 2)) =
                σsq * Real.exp ((1 - U) / 2) := by
            rw [← Finset.sum_mul]
            have : ∑ i : Fin n, (v i) ^ 2 = 1 := hv
            rw [this, one_mul]
          rw [hdiag_eq]
          have hcs : (∑ i : Fin n, |v i| * Real.sqrt (u i)) ^ 2 ≤ U := by
            have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
              (fun i : Fin n => |v i|) (fun i : Fin n => Real.sqrt (u i))
            have h1 : ∑ i : Fin n, |v i| ^ 2 = 1 := by
              simpa [euclidNormSq, sq_abs] using hv
            have h2' : ∑ i : Fin n, (Real.sqrt (u i)) ^ 2 = U := by
              refine Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hu0 i)
            rw [h1, h2', one_mul] at h
            exact h
          have hmul := mul_le_mul_of_nonneg_right hcs
            (mul_nonneg hσ0 (Real.exp_pos (1 - U / 2)).le)
          exact add_le_add le_rfl (hmul.trans_eq (mul_comm _ _))
  -- Bound both error terms by `(5 * exp 1 * σsq) * exp (-U / 4)`
  have he1 : Real.exp ((1 - U) / 2) ≤ Real.exp 1 * Real.exp (-U / 4) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have he2 : Real.exp (1 - U / 2) * U ≤ 4 * Real.exp 1 * Real.exp (-U / 4) := by
    have hsplit : Real.exp (1 - U / 2) = Real.exp 1 * Real.exp (-U / 4) * Real.exp (-U / 4) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hsplit]
    have hu_exp := mul_exp_neg_div_four_le hU0
    calc Real.exp 1 * Real.exp (-U / 4) * Real.exp (-U / 4) * U
        = Real.exp 1 * Real.exp (-U / 4) * (U * Real.exp (-U / 4)) := by ring
      _ ≤ Real.exp 1 * Real.exp (-U / 4) * 4 :=
          mul_le_mul_of_nonneg_left hu_exp (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      _ = 4 * Real.exp 1 * Real.exp (-U / 4) := by ring
  calc ‖(∏ k : Fin n, charFunReal μ (t * a k)) + _‖
      ≤ ‖∏ k : Fin n, charFunReal μ (t * a k)‖ + ‖∑ i : Fin n, ∑ j : Fin n, _‖ := norm_add_le _ _
    _ ≤ Real.exp (-U / 4) + (σsq * Real.exp ((1 - U) / 2) + σsq * Real.exp (1 - U / 2) * U) :=
        add_le_add hterm0 hsum_bd
    _ ≤ Real.exp (-U / 4) +
          (σsq * (Real.exp 1 * Real.exp (-U / 4)) + σsq * (4 * Real.exp 1 * Real.exp (-U / 4))) := by
        refine add_le_add le_rfl (add_le_add ?_ ?_)
        · exact mul_le_mul_of_nonneg_left he1 hσ0
        · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left he2 hσ0
    _ = (1 + 5 * Real.exp 1 * σsq) * Real.exp (-U / 4) := by ring

end KrishnapurSarkarAnticoncentration
