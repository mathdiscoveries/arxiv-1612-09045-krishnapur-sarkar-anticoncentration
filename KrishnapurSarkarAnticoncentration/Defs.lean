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

/-! # Definitions for Exact Moment Characterization of Relative Anti-Concentration -/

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

end KrishnapurSarkarAnticoncentration
