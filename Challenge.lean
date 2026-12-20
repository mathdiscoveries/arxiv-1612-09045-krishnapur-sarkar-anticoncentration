/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Independence.Basic

/-! # Challenge: Exact Moment Characterization for Relative Anti-Concentration -/

@[expose] public section

open scoped ENNReal MeasureTheory
open MeasureTheory ProbabilityTheory

namespace KrishnapurSarkarAnticoncentration

/-- Euclidean inner product `a · x = ∑ i, a i * x i` on `Fin n → ℝ`. -/
def dotProd {n : ℕ} (a x : Fin n → ℝ) : ℝ := ∑ i : Fin n, a i * x i

/-- Squared Euclidean norm `‖a‖₂² = ∑ i, (a i)²` on `Fin n → ℝ`. -/
def euclidNormSq {n : ℕ} (a : Fin n → ℝ) : ℝ := ∑ i : Fin n, (a i) ^ 2

/-- `t > 0` satisfies `dist(t a, ℤⁿ) ≤ min(γ, t / 10)` in Euclidean norm (for `γ > 0`). -/
def HasSmallLatticeDist {n : ℕ} (a : Fin n → ℝ) (γ t : ℝ) : Prop :=
  0 < t ∧ ∃ z : Fin n → ℤ,
    euclidNormSq (fun i => t * a i - (z i : ℝ)) ≤ γ ^ 2 ∧
    100 * euclidNormSq (fun i => t * a i - (z i : ℝ)) ≤ t ^ 2

/-- Essential LCD `D_γ(a) = inf {t > 0 : dist(ta, ℤⁿ) ≤ min(γ, t/10)}` in `ℝ≥0∞`. -/
noncomputable def essentialLCD {n : ℕ} (γ : ℝ) (a : Fin n → ℝ) : ℝ≥0∞ :=
  sInf { r : ℝ≥0∞ | ∃ t : ℝ, HasSmallLatticeDist a γ t ∧ r = ENNReal.ofReal t }

/-- A probability measure `μ` on `ℝ` is nondegenerate (not a point mass). -/
def IsNondegenerate (μ : Measure ℝ) : Prop := ∀ c : ℝ, μ {c} < 1

/-- Finite second moment `E[X²] < ∞`. -/
def HasFiniteSecondMoment (μ : Measure ℝ) : Prop := Integrable (fun x : ℝ => x ^ 2) μ

/-- Integrable with zero mean `E[X] = 0`. -/
def HasZeroMean (μ : Measure ℝ) : Prop :=
  Integrable (fun x : ℝ => x) μ ∧ ∫ x : ℝ, x ∂μ = 0

/-- Parameterized relative anti-concentration inequality (A) of `arXiv:1612.09045v2` Theorem 7. -/
def SatisfiesRelAntiConc (μ : Measure ℝ) (C c : ℝ) : Prop :=
  0 < C ∧ 0 < c ∧
    ∀ (n : ℕ) (_ : 1 ≤ n) (a b : Fin n → ℝ) (_ : euclidNormSq a = 1) (γ : ℝ) (_ : 0 < γ),
      Measure.pi (fun _ : Fin n => μ) { x : Fin n → ℝ | |dotProd a x| ≤ |dotProd b x| } ≤
        ENNReal.ofReal C * (ENNReal.ofReal (Real.sqrt (euclidNormSq b)) +
          (essentialLCD γ a)⁻¹ + ENNReal.ofReal (Real.exp (-c * γ ^ 2)))

/-- Symmetric centered integrable heavy-tailed law with density `(3/4)|x|^{-5/2}` on `|x| ≥ 1`. -/
noncomputable def symmetricPowerLaw : Measure ℝ :=
  volume.withDensity (fun x : ℝ =>
    if 1 ≤ |x| then ENNReal.ofReal ((3 / 4 : ℝ) * |x| ^ (-(5 / 2 : ℝ))) else 0)

/-- Second-moment small-ball inequality (Equation (B)). -/
theorem smallBall_secondMoment_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hnd : IsNondegenerate μ) (h2 : HasFiniteSecondMoment μ) (h0 : HasZeroMean μ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (n : ℕ) (_ : 1 ≤ n) (a v : Fin n → ℝ)
        (_ : euclidNormSq a = 1) (_ : euclidNormSq v = 1)
        (h γ : ℝ) (_ : 0 < h) (_ : 0 < γ),
        ∫⁻ x, ENNReal.ofReal (1 + (dotProd v x) ^ 2)
            ∂((Measure.pi (fun _ : Fin n => μ)).restrict { x | |dotProd a x| ≤ h }) ≤
          ENNReal.ofReal C *
            (ENNReal.ofReal h + (essentialLCD γ a)⁻¹ + ENNReal.ofReal (Real.exp (-c * γ ^ 2))) := by
  sorry

/-- Sufficiency (generalizing Sodin's Theorem 7 without symmetry or sub-exponentiality). -/
theorem relAntiConc_of_zeroMean_finiteSecondMoment (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hnd : IsNondegenerate μ) (h2 : HasFiniteSecondMoment μ) (h0 : HasZeroMean μ) :
    ∃ C c : ℝ, SatisfiesRelAntiConc μ C c := by
  sorry

/-- Absorption of `exp(-c γ²)` at `γ = K √n` (`K ≥ 1/2`), establishing Equation (1). -/
theorem relAntiConc_sqrtScale_absorbs_exp (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hnd : IsNondegenerate μ) (h2 : HasFiniteSecondMoment μ) (h0 : HasZeroMean μ)
    (K : ℝ) (hK : 1 / 2 ≤ K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (_ : 1 ≤ n) (a b : Fin n → ℝ) (_ : euclidNormSq a = 1),
        Measure.pi (fun _ : Fin n => μ) { x : Fin n → ℝ | |dotProd a x| ≤ |dotProd b x| } ≤
          ENNReal.ofReal C * (ENNReal.ofReal (Real.sqrt (euclidNormSq b)) +
            (essentialLCD (K * Real.sqrt (n : ℝ)) a)⁻¹) := by
  sorry

/-- Strong necessity & obstruction to Equation (1) and (A) at every scale `γ = K √n`. -/
theorem relAntiConc_sqrtScale_obstruction (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hnd : IsNondegenerate μ) (hfail : ¬ (HasFiniteSecondMoment μ ∧ HasZeroMean μ))
    (K C c : ℝ) (hK : 0 < K) (hC : 0 < C) (hc : 0 < c) :
    ∃ (n : ℕ) (_ : 1 ≤ n) (a b : Fin n → ℝ) (_ : euclidNormSq a = 1),
      ENNReal.ofReal C * (ENNReal.ofReal (Real.sqrt (euclidNormSq b)) +
        (essentialLCD (K * Real.sqrt (n : ℝ)) a)⁻¹ +
        ENNReal.ofReal (Real.exp (-c * (K * Real.sqrt (n : ℝ)) ^ 2))) <
      Measure.pi (fun _ : Fin n => μ) { x : Fin n → ℝ | |dotProd a x| ≤ |dotProd b x| } := by
  sorry

/-- Main Theorem: Exact moment characterization for parameterized relative anti-concentration. -/
theorem relAntiConc_iff_zeroMean_finiteSecondMoment (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hnd : IsNondegenerate μ) :
    (∃ C c : ℝ, SatisfiesRelAntiConc μ C c) ↔ HasFiniteSecondMoment μ ∧ HasZeroMean μ := by
  sorry

/-- Explicit centered symmetric integrable nondegenerate probability measure (`(3/4)|x|^{-5/2}`
on `|x| ≥ 1`) with infinite second moment that fails `SatisfiesRelAntiConc` (inequality `(A)`);
combining its conjuncts with `relAntiConc_sqrtScale_obstruction` refutes normalized Equation (1) /
unrestricted Conjecture (1) at every scale `γ = K √n` (`K > 0`). -/
theorem symmetricPowerLaw_refutes_conjecture :
    IsProbabilityMeasure symmetricPowerLaw ∧ IsNondegenerate symmetricPowerLaw ∧
    Measure.map Neg.neg symmetricPowerLaw = symmetricPowerLaw ∧
    HasZeroMean symmetricPowerLaw ∧ ¬ HasFiniteSecondMoment symmetricPowerLaw ∧
    ¬ ∃ C c : ℝ, SatisfiesRelAntiConc symmetricPowerLaw C c := by
  sorry

/-- Probability-space transfer for any Lean `Type 0` space `(Ω : Type, ℙ)` and i.i.d.
`X : Fin n → Ω → ℝ` with common law `μ` (universe fixed at `Type`, not universe-polymorphic). -/
theorem relAntiConc_iIndepFun_eq_pi {Ω : Type} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [IsProbabilityMeasure ℙ] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {n : ℕ} (X : Fin n → Ω → ℝ) (hmeas : ∀ i, AEMeasurable (X i) ℙ)
    (hind : iIndepFun X ℙ) (hlaw : ∀ i, ℙ.map (X i) = μ) (a b : Fin n → ℝ) :
    ℙ { ω : Ω | |∑ i : Fin n, a i * X i ω| ≤ |∑ i : Fin n, b i * X i ω| } =
      Measure.pi (fun _ : Fin n => μ) { x : Fin n → ℝ | |dotProd a x| ≤ |dotProd b x| } := by
  sorry

end KrishnapurSarkarAnticoncentration
