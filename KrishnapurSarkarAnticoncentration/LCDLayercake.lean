/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KrishnapurSarkarAnticoncentration.Defs
import KrishnapurSarkarAnticoncentration.BasicBounds
import KrishnapurSarkarAnticoncentration.FourierBound
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetrization, Essential LCD Sublevel Diameter, Layer Cake, and Equation (B)

Proves:
1. Symmetrization identity `1 - ‖φ(s)‖² = ∫ (1 - cos(2π s (x - y))) ∂(μ × μ)`.
2. Nondegeneracy band `∃ 0 < l < L, (μ × μ){l ≤ |x - y| ≤ L} > 0`.
3. Elementary Jensen bound `exp(-U / 4) ≤ E_*[exp(-2 p d(t Y)²)]`.
4. Essential LCD lower bound `essentialLCD γ a ≥ 1 / 2` for unit `a`.
5. Sublevel volume bound and layer-cake integral estimate (Equation (D)).
6. Second-moment small-ball inequality `smallBall_secondMoment_bound` (Equation (B)).
-/

@[expose] public section

open scoped Real ENNReal MeasureTheory Topology
open MeasureTheory Set Filter

namespace KrishnapurSarkarAnticoncentration

/-! ### Part 1: Nondegeneracy Band and Symmetrized Jensen Bound -/

/-- Nondegeneracy (`∀ c, μ {c} < 1`) produces `0 < l < L` with `(μ × μ){l ≤ |x - y| ≤ L} > 0`. -/
private lemma exists_symmetrized_band_of_nondegenerate (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hnd : IsNondegenerate μ) :
    ∃ l L : ℝ, 0 < l ∧ l < L ∧
      0 < (μ.prod μ) { p : ℝ × ℝ | l ≤ |p.1 - p.2| ∧ |p.1 - p.2| ≤ L } := by
  -- Show `(μ.prod μ) {p | p.1 = p.2} < 1`
  have hdiag_meas : MeasurableSet { p : ℝ × ℝ | p.1 = p.2 } :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have hdiag_lt_one : (μ.prod μ) { p : ℝ × ℝ | p.1 = p.2 } < 1 := by
    rw [Measure.prod_apply hdiag_meas]
    have hsec : ∀ x : ℝ, Prod.mk x ⁻¹' { p : ℝ × ℝ | p.1 = p.2 } = {x} := by
      intro x; ext y; simp [eq_comm]
    simp_rw [hsec]
    -- Cover `ℝ` by `A_k = {x | μ {x} ≤ 1 - 1/(k+1)}`; some `A_k` has positive measure
    let A : ℕ → Set ℝ := fun k => { x : ℝ | μ {x} ≤ 1 - ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ }
    have hcover : (⋃ k : ℕ, A k) = univ := by
      ext x
      simp only [mem_iUnion, mem_univ, iff_true, A, mem_setOf_eq]
      have hx_lt : μ {x} < 1 := hnd x
      have hpos : 0 < 1 - (μ {x}).toReal := by
        have h1 : (μ {x}).toReal < 1 := by
          have hne : μ {x} ≠ ⊤ := measure_ne_top μ _
          have := (ENNReal.toReal_lt_toReal hne ENNReal.one_ne_top).mpr hx_lt
          simpa using this
        linarith
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
      refine ⟨k, ?_⟩
      have hle_real : (μ {x}).toReal ≤ 1 - 1 / ((k : ℝ) + 1) := by linarith
      have hsub_eq : 1 - ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 - 1 / ((k : ℝ) + 1)) := by
        rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one,
          one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
        congr 2
        rw [ENNReal.ofReal_add (Nat.cast_nonneg k) zero_le_one, ENNReal.ofReal_natCast,
          ENNReal.ofReal_one]
        simp
      rw [hsub_eq, ← ENNReal.ofReal_toReal (measure_ne_top μ {x})]
      exact ENNReal.ofReal_le_ofReal hle_real
    have hex_k : ∃ k : ℕ, 0 < μ (A k) := by
      by_contra hno
      push Not at hno
      have h0 : μ (⋃ k : ℕ, A k) = 0 := by
        refine le_antisymm ?_ bot_le
        calc μ (⋃ k : ℕ, A k) ≤ ∑' k : ℕ, μ (A k) := measure_iUnion_le A
          _ = ∑' _ : ℕ, (0 : ℝ≥0∞) := by
              congr 1; funext k; exact le_antisymm (hno k) bot_le
          _ = 0 := by simp
      rw [hcover, measure_univ] at h0
      exact one_ne_zero h0
    obtain ⟨k, hk_pos⟩ := hex_k
    have hA_meas : MeasurableSet (A k) := by
      -- Since `μ {x}` is measurable via `Prod.mk`, use `measurable_measure_prodMk_left`
      have hm : Measurable (fun x : ℝ => μ (Prod.mk x ⁻¹' { p : ℝ × ℝ | p.1 = p.2 })) :=
        measurable_measure_prodMk_left hdiag_meas
      simp_rw [hsec] at hm
      exact measurableSet_le hm measurable_const
    have hsplit :
        ∫⁻ x, μ {x} ∂μ = (∫⁻ x in A k, μ {x} ∂μ) + (∫⁻ x in (A k)ᶜ, μ {x} ∂μ) := by
      rw [← lintegral_add_compl _ hA_meas]
    rw [hsplit]
    have h1 : ∫⁻ x in A k, μ {x} ∂μ ≤ (1 - ((k + 1 : ℕ) : ℝ≥0∞)⁻¹) * μ (A k) := by
      calc ∫⁻ x in A k, μ {x} ∂μ
          ≤ ∫⁻ _ in A k, (1 - ((k + 1 : ℕ) : ℝ≥0∞)⁻¹) ∂μ :=
            lintegral_mono_ae ((ae_restrict_mem hA_meas).mono fun x hx => hx)
        _ = (1 - ((k + 1 : ℕ) : ℝ≥0∞)⁻¹) * μ (A k) := by simp
    have h2 : ∫⁻ x in (A k)ᶜ, μ {x} ∂μ ≤ μ (A k)ᶜ := by
      calc ∫⁻ x in (A k)ᶜ, μ {x} ∂μ
          ≤ ∫⁻ _ in (A k)ᶜ, (1 : ℝ≥0∞) ∂μ :=
            lintegral_mono fun x => (hnd x).le
        _ = μ (A k)ᶜ := by simp
    have hstrict : (1 - ((k + 1 : ℕ) : ℝ≥0∞)⁻¹) * μ (A k) < 1 * μ (A k) := by
      refine ENNReal.mul_lt_mul_left hk_pos.ne' (measure_ne_top μ _) ?_
      have hinv_pos : (0 : ℝ≥0∞) < ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.inv_pos]
        exact ENNReal.natCast_ne_top (k + 1)
      have hinv_le : ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ 1 := by
        rw [ENNReal.inv_le_one]
        exact_mod_cast Nat.succ_pos k
      exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hinv_pos.ne'
    have hsum_univ : μ (A k) + μ (A k)ᶜ = 1 := by
      rw [← measure_union disjoint_compl_right hA_meas.compl, union_compl_self, measure_univ]
    calc (∫⁻ x in A k, μ {x} ∂μ) + (∫⁻ x in (A k)ᶜ, μ {x} ∂μ)
        ≤ (1 - ((k + 1 : ℕ) : ℝ≥0∞)⁻¹) * μ (A k) + μ (A k)ᶜ := add_le_add h1 h2
      _ < 1 * μ (A k) + μ (A k)ᶜ :=
          ENNReal.add_lt_add_right (measure_ne_top μ _) hstrict
      _ = 1 := by rw [one_mul, hsum_univ]
  have hne_pos : 0 < (μ.prod μ) { p : ℝ × ℝ | p.1 ≠ p.2 } := by
    have hcompl : { p : ℝ × ℝ | p.1 ≠ p.2 } = { p : ℝ × ℝ | p.1 = p.2 }ᶜ := rfl
    rw [hcompl, measure_compl hdiag_meas (measure_ne_top _ _), measure_univ]
    exact tsub_pos_of_lt hdiag_lt_one
  let B : ℕ → Set (ℝ × ℝ) := fun m =>
    { p : ℝ × ℝ | (1 : ℝ) / ((m : ℝ) + 1) ≤ |p.1 - p.2| ∧ |p.1 - p.2| ≤ (m : ℝ) + 2 }
  have hsub : { p : ℝ × ℝ | p.1 ≠ p.2 } ⊆ ⋃ m : ℕ, B m := by
    intro p hp
    have habs_pos : 0 < |p.1 - p.2| := abs_pos.mpr (sub_ne_zero.mpr hp)
    obtain ⟨m₁, hm₁⟩ := exists_nat_one_div_lt habs_pos
    obtain ⟨m₂, hm₂⟩ := exists_nat_gt |p.1 - p.2|
    refine mem_iUnion.mpr ⟨max m₁ m₂, ?_, ?_⟩
    · have hle : ((m₁ : ℝ) + 1) ≤ ((max m₁ m₂ : ℕ) : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right (le_max_left m₁ m₂) 1
      have hdiv : 1 / (((max m₁ m₂ : ℕ) : ℝ) + 1) ≤ 1 / ((m₁ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hle
      linarith
    · have hle : (m₂ : ℝ) ≤ ((max m₁ m₂ : ℕ) : ℝ) := by exact_mod_cast le_max_right m₁ m₂
      linarith
  have hex_m : ∃ m : ℕ, 0 < (μ.prod μ) (B m) := by
    by_contra hno
    push Not at hno
    have h0 : (μ.prod μ) { p : ℝ × ℝ | p.1 ≠ p.2 } ≤ 0 := by
      calc (μ.prod μ) { p : ℝ × ℝ | p.1 ≠ p.2 }
          ≤ (μ.prod μ) (⋃ m : ℕ, B m) := measure_mono hsub
        _ ≤ ∑' m : ℕ, (μ.prod μ) (B m) := measure_iUnion_le B
        _ = ∑' _ : ℕ, (0 : ℝ≥0∞) := by
            congr 1; funext m; exact le_antisymm (hno m) bot_le
        _ = 0 := by simp
    exact not_lt_of_ge h0 hne_pos
  obtain ⟨m, hm_pos⟩ := hex_m
  refine ⟨1 / ((m : ℝ) + 1), (m : ℝ) + 2, by positivity, ?_, hm_pos⟩
  have h1 : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Elementary Jensen inequality for `x ↦ exp (-x)` on any probability measure `ν`:
`exp (-∫ f ∂ν) ≤ ∫ exp (-f) ∂ν` for any integrable `f : α → ℝ`. -/
private lemma exp_neg_integral_le_integral_exp_neg {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] {f : α → ℝ}
    (hf : Integrable f ν) (hexp : Integrable (fun x => Real.exp (-f x)) ν) :
    Real.exp (-(∫ x, f x ∂ν)) ≤ ∫ x, Real.exp (-f x) ∂ν := by
  set m : ℝ := ∫ x, f x ∂ν
  have hpt : ∀ x : α, Real.exp (-m) * (1 + m - f x) ≤ Real.exp (-f x) := by
    intro x
    have h := Real.add_one_le_exp (m - f x)
    have hmul := mul_le_mul_of_nonneg_left h (Real.exp_pos (-m)).le
    rw [← Real.exp_add, show -m + (m - f x) = -f x by ring] at hmul
    linarith
  have hint_lhs : Integrable (fun x => Real.exp (-m) * (1 + m - f x)) ν :=
    ((integrable_const (1 + m)).sub hf).const_mul (Real.exp (-m))
  have hle := integral_mono hint_lhs hexp hpt
  rw [integral_const_mul, integral_sub (integrable_const (1 + m)) hf, integral_const,
    probReal_univ, one_smul] at hle
  have hm_eq : ∫ a : α, f a ∂ν = m := rfl
  rw [hm_eq] at hle
  have hzero : 1 + m - m = 1 := by ring
  simpa [hzero] using hle

/-- Symmetrization + Jensen inequality: for `E = {l ≤ |p.1 - p.2| ≤ L}` with `p = (μ × μ) E > 0`
and conditional probability measure `ν = ((μ × μ) E)⁻¹ • (μ × μ).restrict E`,
`exp (-U / 4) ≤ ∫ q, exp (-2 * p.toReal * d(t (q.1 - q.2))²) ∂ν`. -/
private lemma exp_neg_U_div_four_le_symmetrized (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {l L : ℝ} {E : Set (ℝ × ℝ)}
    (hE_eq : E = { p : ℝ × ℝ | l ≤ |p.1 - p.2| ∧ |p.1 - p.2| ≤ L })
    (hE_pos : 0 < (μ.prod μ) E) {n : ℕ} (a : Fin n → ℝ) (t : ℝ) :
    let p_val : ℝ := ((μ.prod μ) E).toReal
    let ν : Measure (ℝ × ℝ) := ((μ.prod μ) E)⁻¹ • (μ.prod μ).restrict E
    Real.exp (-(∑ j : Fin n, (1 - ‖charFunReal μ (t * a j)‖ ^ 2)) / 4) ≤
      ∫ q : ℝ × ℝ,
        Real.exp (-2 * p_val * distToIntVecSq (fun j => t * (q.1 - q.2) * a j)) ∂ν := by
  intro p_val ν
  have hE_meas : MeasurableSet E := by
    rw [hE_eq]
    have hcont : Continuous (fun p : ℝ × ℝ => |p.1 - p.2|) :=
      continuous_abs.comp (continuous_fst.sub continuous_snd)
    exact (measurableSet_le measurable_const hcont.measurable).inter
      (measurableSet_le hcont.measurable measurable_const)
  have hE_ne_top : (μ.prod μ) E ≠ ⊤ := measure_ne_top _ _
  have hp_pos : 0 < p_val := ENNReal.toReal_pos hE_pos.ne' hE_ne_top
  haveI : IsProbabilityMeasure ν := by
    constructor
    simp only [ν, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hE_pos.ne' hE_ne_top
  -- Bound `U ≥ 8 * p_val * ∫ q, distToIntVecSq (t (q.1 - q.2) a) ∂ν`
  have hdist_meas : Measurable (fun q : ℝ × ℝ => distToIntVecSq (fun j => t * (q.1 - q.2) * a j)) := by
    unfold distToIntVecSq euclidNormSq
    refine Finset.measurable_sum Finset.univ fun j _ => ?_
    have h1 : Measurable (fun q : ℝ × ℝ => t * (q.1 - q.2) * a j) := by fun_prop
    exact (h1.sub (measurable_round_real.comp h1)).pow_const 2
  have hdist_bd : ∀ q : ℝ × ℝ,
      distToIntVecSq (fun j => t * (q.1 - q.2) * a j) ≤ (n : ℝ) / 4 := by
    intro q
    unfold distToIntVecSq euclidNormSq
    calc ∑ j : Fin n, (t * (q.1 - q.2) * a j - (round (t * (q.1 - q.2) * a j) : ℝ)) ^ 2
        ≤ ∑ _j : Fin n, (1 / 4 : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h := abs_sub_round (t * (q.1 - q.2) * a j)
          rw [← sq_abs]
          nlinarith [abs_nonneg (t * (q.1 - q.2) * a j - (round (t * (q.1 - q.2) * a j) : ℝ))]
      _ = (n : ℝ) / 4 := by simp [div_eq_mul_inv]
  have hdist_int : Integrable (fun q : ℝ × ℝ =>
      2 * p_val * distToIntVecSq (fun j => t * (q.1 - q.2) * a j)) ν := by
    refine Integrable.of_bound (hdist_meas.const_mul (2 * p_val)).aestronglyMeasurable
      (2 * p_val * ((n : ℝ) / 4)) (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (distToIntVecSq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hdist_bd q) (by positivity)
  have hexp_int : Integrable (fun q : ℝ × ℝ =>
      Real.exp (-(2 * p_val * distToIntVecSq (fun j => t * (q.1 - q.2) * a j)))) ν := by
    refine Integrable.of_bound
      (Real.continuous_exp.measurable.comp (hdist_meas.const_mul (2 * p_val)).neg).aestronglyMeasurable
      1 (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by nlinarith [distToIntVecSq_nonneg (fun j => t * (q.1 - q.2) * a j)])
  have hU_ge :
      2 * p_val * (∫ q : ℝ × ℝ, distToIntVecSq (fun j => t * (q.1 - q.2) * a j) ∂ν) ≤
        (∑ j : Fin n, (1 - ‖charFunReal μ (t * a j)‖ ^ 2)) / 4 := by
    have hcos_ge : ∀ j : Fin n,
        8 * p_val * (∫ q : ℝ × ℝ, (t * (q.1 - q.2) * a j - (round (t * (q.1 - q.2) * a j) : ℝ)) ^ 2 ∂ν) ≤
          1 - ‖charFunReal μ (t * a j)‖ ^ 2 := by
      intro j
      rw [one_sub_norm_sq_charFun_eq_prod_cos μ (t * a j)]
      have hint_cos : Integrable (fun q : ℝ × ℝ => 1 - Real.cos (2 * Real.pi * (t * a j) * (q.1 - q.2)))
          (μ.prod μ) := by
        refine Integrable.of_bound
          (continuous_const.sub (Real.continuous_cos.comp
            (continuous_const.mul (continuous_fst.sub continuous_snd)))).aestronglyMeasurable
          2 (Eventually.of_forall fun q => ?_)
        rw [Real.norm_eq_abs]
        have h := Real.abs_cos_le_one (2 * Real.pi * (t * a j) * (q.1 - q.2))
        rw [abs_le] at h ⊢
        constructor <;> linarith
      have hint_sq : Integrable (fun q : ℝ × ℝ =>
          (t * (q.1 - q.2) * a j - (round (t * (q.1 - q.2) * a j) : ℝ)) ^ 2)
          ((μ.prod μ).restrict E) := by
        have hm : Measurable (fun q : ℝ × ℝ => t * (q.1 - q.2) * a j) := by fun_prop
        refine Integrable.of_bound
          ((hm.sub (measurable_round_real.comp hm)).pow_const 2).aestronglyMeasurable
          (1 / 4) (Eventually.of_forall fun q => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        have h := abs_sub_round (t * (q.1 - q.2) * a j)
        nlinarith [abs_nonneg (t * (q.1 - q.2) * a j - (round (t * (q.1 - q.2) * a j) : ℝ))]
      have hsmul_int :
          p_val * ∫ q : ℝ × ℝ, (t * (q.1 - q.2) * a j - (round (t * (q.1 - q.2) * a j) : ℝ)) ^ 2 ∂ν =
            ∫ q : ℝ × ℝ, (t * (q.1 - q.2) * a j - (round (t * (q.1 - q.2) * a j) : ℝ)) ^ 2
              ∂((μ.prod μ).restrict E) := by
        simp only [ν, p_val, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv]
        rw [← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul]
      calc 8 * p_val * ∫ q, (t * (q.1 - q.2) * a j - (round (t * (q.1 - q.2) * a j) : ℝ)) ^ 2 ∂ν
          = 8 * (p_val * ∫ q, (t * (q.1 - q.2) * a j - (round (t * (q.1 - q.2) * a j) : ℝ)) ^ 2 ∂ν) := by ring
        _ = 8 * ∫ q, (t * (q.1 - q.2) * a j - (round (t * (q.1 - q.2) * a j) : ℝ)) ^ 2
              ∂((μ.prod μ).restrict E) := by rw [hsmul_int]
        _ = ∫ q in E, 8 * (t * (q.1 - q.2) * a j - (round (t * (q.1 - q.2) * a j) : ℝ)) ^ 2
              ∂(μ.prod μ) := (integral_const_mul 8 _).symm
        _ ≤ ∫ q in E, (1 - Real.cos (2 * Real.pi * (t * a j) * (q.1 - q.2))) ∂(μ.prod μ) := by
            refine setIntegral_mono_on (hint_sq.const_mul 8) hint_cos.integrableOn hE_meas fun q _ => ?_
            have h := one_sub_cos_two_pi_ge (t * (q.1 - q.2) * a j)
            simpa only [show 2 * Real.pi * (t * (q.1 - q.2) * a j) =
              2 * Real.pi * (t * a j) * (q.1 - q.2) by ring] using h
        _ ≤ ∫ q, (1 - Real.cos (2 * Real.pi * (t * a j) * (q.1 - q.2))) ∂(μ.prod μ) := by
            refine setIntegral_le_integral hint_cos (Eventually.of_forall fun q => ?_)
            exact sub_nonneg.mpr (Real.cos_le_one (2 * Real.pi * (t * a j) * (q.1 - q.2)))
    have hsum_ge := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hcos_ge j
    rw [← Finset.mul_sum, ← integral_finsetSum] at hsum_ge
    · unfold distToIntVecSq euclidNormSq
      linarith
    · intro j _
      have hm : Measurable (fun q : ℝ × ℝ => t * (q.1 - q.2) * a j) := by fun_prop
      refine Integrable.of_bound
        ((hm.sub (measurable_round_real.comp hm)).pow_const 2).aestronglyMeasurable
        (1 / 4) (Eventually.of_forall fun q => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      have h := abs_sub_round (t * (q.1 - q.2) * a j)
      nlinarith [abs_nonneg (t * (q.1 - q.2) * a j - (round (t * (q.1 - q.2) * a j) : ℝ))]
  have hjensen := exp_neg_integral_le_integral_exp_neg ν hdist_int hexp_int
  rw [integral_const_mul] at hjensen
  calc Real.exp (-(∑ j : Fin n, (1 - ‖charFunReal μ (t * a j)‖ ^ 2)) / 4)
      ≤ Real.exp (-(2 * p_val * ∫ q, distToIntVecSq (fun j => t * (q.1 - q.2) * a j) ∂ν)) :=
        Real.exp_le_exp.mpr (by linarith)
    _ ≤ ∫ q, Real.exp (-(2 * p_val * distToIntVecSq (fun j => t * (q.1 - q.2) * a j))) ∂ν :=
        hjensen
    _ = ∫ q, Real.exp (-2 * p_val * distToIntVecSq (fun j => t * (q.1 - q.2) * a j)) ∂ν := by
        refine integral_congr_ae (Eventually.of_forall fun q => by try dsimp only; congr 1; ring)

/-! ### Part 2: Essential LCD Lower Bound, Sublevel Diameter, and Layer Cake (Equation (D)) -/

/-- For every unit vector `a` and `γ > 0`, `essentialLCD γ a ≥ 1 / 2`. -/
private lemma essentialLCD_ge_half {n : ℕ} {a : Fin n → ℝ} (ha : euclidNormSq a = 1) (γ : ℝ) :
    ENNReal.ofReal (1 / 2 : ℝ) ≤ essentialLCD γ a := by
  unfold essentialLCD
  refine le_sInf ?_
  rintro r ⟨t, ⟨ht_pos, z, _, h100⟩, rfl⟩
  refine ENNReal.ofReal_le_ofReal ?_
  by_contra hlt
  push Not at hlt
  have hle_dist : distToIntVecSq (fun i => t * a i) ≤ euclidNormSq (fun i => t * a i - (z i : ℝ)) :=
    distToIntVecSq_le_of_int (fun i => t * a i) z
  have hround0 : ∀ i : Fin n, round (t * a i) = 0 := by
    intro i
    have hai_sq : (a i) ^ 2 ≤ 1 := by
      have hle : (a i) ^ 2 ≤ ∑ j : Fin n, (a j) ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (a j)) (Finset.mem_univ i)
      exact hle.trans_eq ha
    have hai : |a i| ≤ 1 := by nlinarith [sq_abs (a i), abs_nonneg (a i)]
    have hta : |t * a i| < 1 / 2 := by
      rw [abs_mul, abs_of_pos ht_pos]
      nlinarith [abs_nonneg (a i)]
    rw [round_eq_zero_iff, mem_Ico]
    rw [abs_lt] at hta
    exact ⟨hta.1.le, hta.2⟩
  have hdist_eq : distToIntVecSq (fun i => t * a i) = t ^ 2 := by
    unfold distToIntVecSq euclidNormSq
    have h1 : ∀ i : Fin n, (t * a i - (round (t * a i) : ℝ)) ^ 2 = t ^ 2 * (a i) ^ 2 := by
      intro i; rw [hround0 i]; simp [mul_pow]
    simp_rw [h1, ← Finset.mul_sum]
    have : ∑ i : Fin n, (a i) ^ 2 = 1 := ha
    rw [this, mul_one]
  rw [hdist_eq] at hle_dist
  nlinarith [sq_pos_of_pos ht_pos]

/-- On any interval `[s, s + L₀]` with `ENNReal.ofReal L₀ < essentialLCD γ a`, for `0 ≤ z < γ / 2`,
the sublevel set `{x ∈ Icc s (s + L₀) | √(distToIntVecSq (x a)) < z}` has Lebesgue measure `≤ 40 z`. -/
private lemma sublevel_volume_on_piece {n : ℕ} {a : Fin n → ℝ} {γ s L₀ z : ℝ}
    (hL₀ : ENNReal.ofReal L₀ < essentialLCD γ a) (hz0 : 0 ≤ z) (hz : z < γ / 2) :
    volume { x ∈ Icc s (s + L₀) | Real.sqrt (distToIntVecSq (fun i => x * a i)) < z } ≤
      ENNReal.ofReal (40 * z) := by
  set A := { x ∈ Icc s (s + L₀) | Real.sqrt (distToIntVecSq (fun i => x * a i)) < z }
  by_cases hne : A.Nonempty
  · rcases hne with ⟨x₀, hx₀I, hx₀d⟩
    have hsub : A ⊆ Icc (x₀ - 20 * z) (x₀ + 20 * z) := by
      intro x ⟨hxI, hxd⟩
      have hdiff_le : |x - x₀| ≤ 20 * z := by
        set w : ℝ := |x - x₀|
        by_cases hw0 : w = 0
        · rw [hw0]; linarith
        · have hw_pos : 0 < w := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hw0)
          have hw_le_L : w ≤ L₀ := by
            rw [abs_le]
            exact ⟨by linarith [hxI.1, hx₀I.2], by linarith [hxI.2, hx₀I.1]⟩
          have hw_lt_D : ENNReal.ofReal w < essentialLCD γ a :=
            (ENNReal.ofReal_le_ofReal hw_le_L).trans_lt hL₀
          have hnot_small : ¬ HasSmallLatticeDist a γ w := by
            intro hsm
            have hle : essentialLCD γ a ≤ ENNReal.ofReal w :=
              sInf_le ⟨w, hsm, rfl⟩
            exact not_lt_of_ge hle hw_lt_D
          have hd_w_eq : distToIntVecSq (fun i => w * a i) =
              distToIntVecSq (fun i => x * a i - x₀ * a i) := by
            by_cases hxx₀ : 0 ≤ x - x₀
            · have : w = x - x₀ := abs_of_nonneg hxx₀
              rw [this]; congr 1; funext i; ring
            · push Not at hxx₀
              have : w = -(x - x₀) := abs_of_neg hxx₀
              rw [this]
              have hneg : (fun i => -(x - x₀) * a i) = fun i => -((x - x₀) * a i) := by
                funext i; ring
              rw [hneg, distToIntVecSq_neg]
              congr 1; funext i; ring
          have hdw_lt : Real.sqrt (distToIntVecSq (fun i => w * a i)) < 2 * z := by
            rw [hd_w_eq]
            calc Real.sqrt (distToIntVecSq (fun i => x * a i - x₀ * a i))
                ≤ Real.sqrt (distToIntVecSq (fun i => x * a i)) +
                    Real.sqrt (distToIntVecSq (fun i => x₀ * a i)) :=
                  sqrt_distToIntVecSq_sub_le _ _
              _ < z + z := add_lt_add hxd hx₀d
              _ = 2 * z := by ring
          have hdw_sq_lt : distToIntVecSq (fun i => w * a i) < (2 * z) ^ 2 := by
            have hnn := distToIntVecSq_nonneg (fun i => w * a i)
            have h1 := pow_lt_pow_left₀ hdw_lt (Real.sqrt_nonneg _) two_ne_zero
            rwa [Real.sq_sqrt hnn] at h1
          have hdw_le_γ : distToIntVecSq (fun i => w * a i) ≤ γ ^ 2 := by
            have : (2 * z) ^ 2 ≤ γ ^ 2 := by nlinarith
            linarith
          have h100_gt : w ^ 2 < 100 * distToIntVecSq (fun i => w * a i) := by
            by_contra hle
            push Not at hle
            exact hnot_small ⟨hw_pos, fun i => round (w * a i), hdw_le_γ, hle⟩
          have hw_sq_lt : w ^ 2 < (20 * z) ^ 2 := by nlinarith
          nlinarith [sq_nonneg (20 * z - w)]
      rw [abs_le] at hdiff_le
      exact ⟨by linarith, by linarith⟩
    calc volume A ≤ volume (Icc (x₀ - 20 * z) (x₀ + 20 * z)) := measure_mono hsub
      _ = ENNReal.ofReal ((x₀ + 20 * z) - (x₀ - 20 * z)) := Real.volume_Icc
      _ = ENNReal.ofReal (40 * z) := by congr 1; ring
  · rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, measure_empty]
    exact bot_le

/-- Elementary improper integral identity:
`∫⁻ z in Ioi d, ENNReal.ofReal (4 * p * z * exp (-2 * p * z²)) = ENNReal.ofReal (exp (-2 * p * d²))`
for `p > 0` and `d ≥ 0`. -/
private lemma lintegral_Ioi_gaussian_deriv {p d : ℝ} (hp : 0 < p) (hd : 0 ≤ d) :
    ∫⁻ z in Ioi d, ENNReal.ofReal (4 * p * z * Real.exp (-2 * p * z ^ 2)) ∂volume =
      ENNReal.ofReal (Real.exp (-2 * p * d ^ 2)) := by
  have hderiv : ∀ z ∈ Ici d,
      HasDerivAt (fun x : ℝ => -Real.exp (-2 * p * x ^ 2))
        (4 * p * z * Real.exp (-2 * p * z ^ 2)) z := by
    intro z _
    have h1 : HasDerivAt (fun x : ℝ => -2 * p * x ^ 2) (-2 * p * (2 * z)) z := by
      simpa using (hasDerivAt_pow 2 z).const_mul (-2 * p)
    have h2 : HasDerivAt (fun x : ℝ => -Real.exp (-2 * p * x ^ 2))
        (-(Real.exp (-2 * p * z ^ 2) * (-2 * p * (2 * z)))) z := (h1.exp).neg
    convert h2 using 1
    ring
  have htend : Tendsto (fun x : ℝ => -Real.exp (-2 * p * x ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => -2 * p * x ^ 2) atTop atBot := by
      have hsq : Tendsto (fun x : ℝ => x ^ 2) atTop atTop :=
        tendsto_pow_atTop (by norm_num : 2 ≠ 0)
      exact Tendsto.const_mul_atTop_of_neg (by linarith) hsq
    simpa using (Real.tendsto_exp_atBot.comp h1).neg
  have hnn : ∀ z ∈ Ioi d, 0 ≤ 4 * p * z * Real.exp (-2 * p * z ^ 2) := by
    intro z hz
    have hz0 : 0 ≤ z := hd.trans (le_of_lt hz)
    positivity
  have hint : IntegrableOn (fun z : ℝ => 4 * p * z * Real.exp (-2 * p * z ^ 2)) (Ioi d) volume :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hnn htend
  have heq : ∫ z in Ioi d, 4 * p * z * Real.exp (-2 * p * z ^ 2) = Real.exp (-2 * p * d ^ 2) := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
    simpa using h
  rw [← heq, ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_mem measurableSet_Ioi).mono hnn)]

/-- Elementary bound `∫⁻ z in Ioi 0, ENNReal.ofReal (160 * p * z² * exp (-2 * p * z²)) ≤ ENNReal.ofReal (160 * (1 + 1 / p))`
for `p > 0`. -/
private lemma lintegral_Ioi_sq_exp_le {p : ℝ} (hp : 0 < p) :
    ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (160 * p * z ^ 2 * Real.exp (-2 * p * z ^ 2)) ∂volume ≤
      ENNReal.ofReal (160 * (1 + 1 / p)) := by
  have hsplit : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi_same)]
  have hpt : ∀ z : ℝ, 160 * p * z ^ 2 * Real.exp (-2 * p * z ^ 2) ≤ 160 * Real.exp (-p * z ^ 2) := by
    intro z
    have h1 : p * z ^ 2 ≤ Real.exp (p * z ^ 2) := by
      have := Real.add_one_le_exp (p * z ^ 2); linarith
    have h2 : p * z ^ 2 * Real.exp (-p * z ^ 2) ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-p * z ^ 2)).le
      rw [← Real.exp_add, show p * z ^ 2 + -p * z ^ 2 = 0 by ring, Real.exp_zero] at hmul
      exact hmul
    have hsplit_e : Real.exp (-2 * p * z ^ 2) = Real.exp (-p * z ^ 2) * Real.exp (-p * z ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit_e]
    calc 160 * p * z ^ 2 * (Real.exp (-p * z ^ 2) * Real.exp (-p * z ^ 2))
        = 160 * (p * z ^ 2 * Real.exp (-p * z ^ 2)) * Real.exp (-p * z ^ 2) := by ring
      _ ≤ 160 * 1 * Real.exp (-p * z ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num)) (Real.exp_pos _).le
      _ = 160 * Real.exp (-p * z ^ 2) := by ring
  have hpart1 :
      ∫⁻ z in Ioc (0 : ℝ) 1, ENNReal.ofReal (160 * p * z ^ 2 * Real.exp (-2 * p * z ^ 2)) ∂volume ≤
        ENNReal.ofReal 160 := by
    calc ∫⁻ z in Ioc (0 : ℝ) 1, ENNReal.ofReal (160 * p * z ^ 2 * Real.exp (-2 * p * z ^ 2)) ∂volume
        ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, ENNReal.ofReal 160 ∂volume := by
          refine lintegral_mono fun z => ?_
          refine ENNReal.ofReal_le_ofReal ((hpt z).trans ?_)
          have : Real.exp (-p * z ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg z])
          linarith
      _ = ENNReal.ofReal 160 := by simp [Real.volume_Ioc]
  have hpart2 :
      ∫⁻ z in Ioi (1 : ℝ), ENNReal.ofReal (160 * p * z ^ 2 * Real.exp (-2 * p * z ^ 2)) ∂volume ≤
        ENNReal.ofReal (160 / p) := by
    have hle_exp :
        ∫⁻ z in Ioi (1 : ℝ), ENNReal.ofReal (160 * p * z ^ 2 * Real.exp (-2 * p * z ^ 2)) ∂volume ≤
          ∫⁻ z in Ioi (1 : ℝ), ENNReal.ofReal (160 * Real.exp (-p * z)) ∂volume := by
      refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono fun z hz => ?_)
      refine ENNReal.ofReal_le_ofReal ((hpt z).trans ?_)
      have hz1 : 1 ≤ z := le_of_lt hz
      have hsq : z ≤ z ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by norm_num)
    refine hle_exp.trans ?_
    have hderiv : ∀ z ∈ Ici (1 : ℝ),
        HasDerivAt (fun x : ℝ => -(160 / p) * Real.exp (-p * x))
          (160 * Real.exp (-p * z)) z := by
      intro z _
      have h1 : HasDerivAt (fun x : ℝ => -p * x) (-p) z := by
        simpa using (hasDerivAt_id z).const_mul (-p)
      have h2 := (h1.exp).const_mul (-(160 / p))
      convert h2 using 1
      field_simp [hp.ne']
    have htend : Tendsto (fun x : ℝ => -(160 / p) * Real.exp (-p * x)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => -p * x) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (-(160 / p))
    have hint : IntegrableOn (fun z : ℝ => 160 * Real.exp (-p * z)) (Ioi (1 : ℝ)) volume :=
      integrableOn_Ioi_deriv_of_nonneg' hderiv (fun z _ => by positivity) htend
    have heval : ∫ z in Ioi (1 : ℝ), 160 * Real.exp (-p * z) = (160 / p) * Real.exp (-p) := by
      have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
      simpa [mul_one] using h
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => by positivity), heval]
    refine ENNReal.ofReal_le_ofReal ?_
    have : Real.exp (-p) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [div_nonneg (show (0 : ℝ) ≤ 160 by norm_num) hp.le]
  calc _ ≤ ENNReal.ofReal 160 + ENNReal.ofReal (160 / p) := add_le_add hpart1 hpart2
    _ = ENNReal.ofReal (160 * (1 + 1 / p)) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by positivity)]
        congr 1; ring

/-- Layer-cake integral bound (Equation (D) of `evidence/proof.md`):
For any interval `[x₁, x₂]` of length `R = x₂ - x₁ ≥ 0`, `p > 0`, unit `a`, and `γ > 0`,
`∫⁻ x in Icc x₁ x₂, ENNReal.ofReal (exp (-2 * p * dist(x a, ℤⁿ)²))`
`≤ ENNReal.ofReal (160 * (1 + 1 / p)) * (1 + ENNReal.ofReal (2 * R) * (essentialLCD γ a)⁻¹)`
`  + ENNReal.ofReal (R * exp (-p * γ² / 2))`. -/
private theorem lintegral_exp_dist_Icc_bound {n : ℕ} {a : Fin n → ℝ} (ha : euclidNormSq a = 1)
    {p γ x₁ x₂ : ℝ} (hp : 0 < p) (hγ : 0 < γ) (hx : x₁ ≤ x₂) :
    let R : ℝ := x₂ - x₁
    ∫⁻ x in Icc x₁ x₂, ENNReal.ofReal (Real.exp (-2 * p * distToIntVecSq (fun i => x * a i))) ∂volume ≤
      ENNReal.ofReal (160 * (1 + 1 / p)) * (1 + ENNReal.ofReal (2 * R) * (essentialLCD γ a)⁻¹) +
        ENNReal.ofReal (R * Real.exp (-p * γ ^ 2 / 2)) := by
  intro R
  have hR0 : 0 ≤ R := sub_nonneg.mpr hx
  set D : ℝ≥0∞ := essentialLCD γ a
  have hD_half : ENNReal.ofReal (1 / 2 : ℝ) ≤ D := essentialLCD_ge_half ha γ
  have hD_pos : 0 < D := (ENNReal.ofReal_pos.mpr (by norm_num)).trans_le hD_half
  -- Cover `Icc x₁ x₂` by `M : ℕ` pieces of length `L₀` with `ENNReal.ofReal L₀ < D`
  -- and `(M : ℝ≥0∞) ≤ 1 + ENNReal.ofReal (2 * R) * D⁻¹`.
  have hcover : ∃ (M : ℕ) (L₀ : ℝ),
      0 ≤ L₀ ∧ ENNReal.ofReal L₀ < D ∧
      (M : ℝ≥0∞) ≤ 1 + ENNReal.ofReal (2 * R) * D⁻¹ ∧
      Icc x₁ x₂ ⊆ ⋃ k : Fin M, Icc (x₁ + (k : ℝ) * L₀) (x₁ + (k : ℝ) * L₀ + L₀) := by
    by_cases hD_top : D = ⊤
    · refine ⟨1, R, hR0, ?_, by simp, ?_⟩
      · rw [hD_top]; exact ENNReal.ofReal_lt_top
      · intro x hxI
        refine mem_iUnion.mpr ⟨⟨0, Nat.zero_lt_one⟩, ?_⟩
        simpa [R] using hxI
    · set dval : ℝ := D.toReal
      have hd_pos : 0 < dval := ENNReal.toReal_pos hD_pos.ne' hD_top
      have hD_eq : D = ENNReal.ofReal dval := (ENNReal.ofReal_toReal hD_top).symm
      set L₀ : ℝ := dval / 2
      have hL₀_pos : 0 < L₀ := by positivity
      set M : ℕ := Nat.floor (R / L₀) + 1
      refine ⟨M, L₀, hL₀_pos.le, ?_, ?_, ?_⟩
      · rw [hD_eq]
        exact ENNReal.ofReal_lt_ofReal_iff hd_pos |>.mpr (by dsimp [L₀]; linarith)
      · have hfloor_le : (Nat.floor (R / L₀) : ℝ) ≤ R / L₀ := Nat.floor_le (div_nonneg hR0 hL₀_pos.le)
        have hM_le : (M : ℝ) ≤ 1 + 2 * R / dval := by
          have : R / L₀ = 2 * R / dval := by dsimp [L₀]; field_simp [hd_pos.ne']
          push_cast [M]
          linarith
        have hM_eq : (M : ℝ≥0∞) = ENNReal.ofReal (M : ℝ) := (ENNReal.ofReal_natCast M).symm
        rw [hM_eq]
        refine (ENNReal.ofReal_le_ofReal hM_le).trans_eq ?_
        rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
          div_eq_mul_inv, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hd_pos, ← hD_eq]
      · intro x hxI
        set q : ℝ := (x - x₁) / L₀
        have hq0 : 0 ≤ q := div_nonneg (sub_nonneg.mpr hxI.1) hL₀_pos.le
        have hq_le : q ≤ R / L₀ := div_le_div_of_nonneg_right (sub_le_sub_right hxI.2 x₁) hL₀_pos.le
        have hk_lt : Nat.floor q < M := by
          have h1 : Nat.floor q ≤ Nat.floor (R / L₀) := Nat.floor_mono hq_le
          omega
        refine mem_iUnion.mpr ⟨⟨Nat.floor q, hk_lt⟩, ?_, ?_⟩
        · have h1 : (Nat.floor q : ℝ) ≤ q := Nat.floor_le hq0
          have h2 : (Nat.floor q : ℝ) * L₀ ≤ x - x₁ := (le_div_iff₀ hL₀_pos).mp h1
          linarith
        · have h1 : q < (Nat.floor q : ℝ) + 1 := Nat.lt_floor_add_one q
          have h2 : x - x₁ < ((Nat.floor q : ℝ) + 1) * L₀ := (div_lt_iff₀ hL₀_pos).mp h1
          linarith
  obtain ⟨M, L₀, hL₀0, hL₀_lt, hM_le, hI_cov⟩ := hcover
  -- Sublevel volume bound on `Icc x₁ x₂` for `0 < z < γ / 2`
  have hsublevel : ∀ z : ℝ, 0 < z → z < γ / 2 →
      volume { x ∈ Icc x₁ x₂ | Real.sqrt (distToIntVecSq (fun i => x * a i)) < z } ≤
        (M : ℝ≥0∞) * ENNReal.ofReal (40 * z) := by
    intro z hz0 hz
    have hsub :
        { x ∈ Icc x₁ x₂ | Real.sqrt (distToIntVecSq (fun i => x * a i)) < z } ⊆
          ⋃ k : Fin M,
            { x ∈ Icc (x₁ + (k : ℝ) * L₀) (x₁ + (k : ℝ) * L₀ + L₀) |
              Real.sqrt (distToIntVecSq (fun i => x * a i)) < z } := by
      intro x ⟨hxI, hxd⟩
      rcases mem_iUnion.mp (hI_cov hxI) with ⟨k, hxk⟩
      exact mem_iUnion.mpr ⟨k, hxk, hxd⟩
    calc volume { x ∈ Icc x₁ x₂ | Real.sqrt (distToIntVecSq (fun i => x * a i)) < z }
        ≤ ∑ k : Fin M,
            volume { x ∈ Icc (x₁ + (k : ℝ) * L₀) (x₁ + (k : ℝ) * L₀ + L₀) |
              Real.sqrt (distToIntVecSq (fun i => x * a i)) < z } :=
          (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
      _ ≤ ∑ _k : Fin M, ENNReal.ofReal (40 * z) :=
          Finset.sum_le_sum fun k _ => sublevel_volume_on_piece hL₀_lt hz0.le hz
      _ = (M : ℝ≥0∞) * ENNReal.ofReal (40 * z) := by simp
  -- Apply Tonelli (`lintegral_lintegral_swap`) to the Gaussian derivative identity
  have hd_meas : Measurable (fun x : ℝ => Real.sqrt (distToIntVecSq (fun i => x * a i))) := by
    refine Real.continuous_sqrt.measurable.comp ?_
    unfold distToIntVecSq euclidNormSq
    refine Finset.measurable_sum Finset.univ fun i _ => ?_
    have h1 : Measurable (fun x : ℝ => x * a i) := by fun_prop
    exact (h1.sub (measurable_round_real.comp h1)).pow_const 2
  have htonelli :
      ∫⁻ x in Icc x₁ x₂, ENNReal.ofReal (Real.exp (-2 * p * distToIntVecSq (fun i => x * a i))) ∂volume =
        ∫⁻ z in Ioi (0 : ℝ),
          volume { x ∈ Icc x₁ x₂ | Real.sqrt (distToIntVecSq (fun i => x * a i)) < z } *
            ENNReal.ofReal (4 * p * z * Real.exp (-2 * p * z ^ 2)) ∂volume := by
    have hrewrite : ∀ x : ℝ,
        ENNReal.ofReal (Real.exp (-2 * p * distToIntVecSq (fun i => x * a i))) =
          ∫⁻ z in Ioi (0 : ℝ),
            { p_xz : ℝ × ℝ | Real.sqrt (distToIntVecSq (fun i => p_xz.1 * a i)) < p_xz.2 }.indicator
              (fun p_xz => ENNReal.ofReal (4 * p * p_xz.2 * Real.exp (-2 * p * p_xz.2 ^ 2)))
              (x, z) ∂volume := by
      intro x
      set d : ℝ := Real.sqrt (distToIntVecSq (fun i => x * a i))
      have hd0 : 0 ≤ d := Real.sqrt_nonneg _
      have hsq : d ^ 2 = distToIntVecSq (fun i => x * a i) := Real.sq_sqrt (distToIntVecSq_nonneg _)
      rw [← hsq, ← lintegral_Ioi_gaussian_deriv hp hd0]
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun z => ?_
      by_cases hzd : d < z
      · have hz0 : 0 < z := lt_of_le_of_lt hd0 hzd
        have hzd' : Real.sqrt (distToIntVecSq (fun i => x * a i)) < z := hzd
        simp [Set.indicator, hzd, hzd', hz0]
      · have hzd' : ¬ Real.sqrt (distToIntVecSq (fun i => x * a i)) < z := hzd
        simp [Set.indicator, hzd, hzd']
    simp_rw [hrewrite]
    have hmeas_ind :
        AEMeasurable (Function.uncurry fun (x z : ℝ) =>
          { p_xz : ℝ × ℝ | Real.sqrt (distToIntVecSq (fun i => p_xz.1 * a i)) < p_xz.2 }.indicator
            (fun p_xz => ENNReal.ofReal (4 * p * p_xz.2 * Real.exp (-2 * p * p_xz.2 ^ 2)))
            (x, z)) ((volume.restrict (Icc x₁ x₂)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      have hm_set : MeasurableSet
          { p_xz : ℝ × ℝ | Real.sqrt (distToIntVecSq (fun i => p_xz.1 * a i)) < p_xz.2 } :=
        measurableSet_lt (hd_meas.comp measurable_fst) measurable_snd
      have hm_val : Measurable (fun p_xz : ℝ × ℝ =>
          ENNReal.ofReal (4 * p * p_xz.2 * Real.exp (-2 * p * p_xz.2 ^ 2))) := by fun_prop
      exact (hm_val.indicator hm_set).aemeasurable
    rw [lintegral_lintegral_swap hmeas_ind]
    refine lintegral_congr fun z => ?_
    have hm_x : MeasurableSet { x : ℝ | Real.sqrt (distToIntVecSq (fun i => x * a i)) < z } :=
      measurableSet_lt hd_meas measurable_const
    have hconst_ind :
        (fun x : ℝ =>
          { p_xz : ℝ × ℝ | Real.sqrt (distToIntVecSq (fun i => p_xz.1 * a i)) < p_xz.2 }.indicator
            (fun p_xz => ENNReal.ofReal (4 * p * p_xz.2 * Real.exp (-2 * p * p_xz.2 ^ 2))) (x, z)) =
        { x : ℝ | Real.sqrt (distToIntVecSq (fun i => x * a i)) < z }.indicator
          (fun _ => ENNReal.ofReal (4 * p * z * Real.exp (-2 * p * z ^ 2))) := by
      funext x
      by_cases h : Real.sqrt (distToIntVecSq (fun i => x * a i)) < z <;> simp [Set.indicator, h]
    rw [hconst_ind, lintegral_indicator hm_x, setLIntegral_const, Measure.restrict_apply hm_x,
      mul_comm]
    congr 2
    ext x
    simp [and_comm]
  rw [htonelli]
  have hsplit_z : Ioi (0 : ℝ) = Ioo (0 : ℝ) (γ / 2) ∪ Ici (γ / 2) := by
    ext z; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
    constructor
    · intro hz
      rcases lt_or_ge z (γ / 2) with h | h
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr h
    · rintro (⟨hz, _⟩ | h)
      · exact hz
      · linarith
  have hdisj_z : Disjoint (Ioo (0 : ℝ) (γ / 2)) (Ici (γ / 2)) := by
    rw [Set.disjoint_left]; intro z h1 h2; linarith [h1.2, mem_Ici.mp h2]
  rw [hsplit_z, lintegral_union measurableSet_Ici hdisj_z]
  -- Bound the two parts
  have hpart1 :
      ∫⁻ z in Ioo (0 : ℝ) (γ / 2),
          volume { x ∈ Icc x₁ x₂ | Real.sqrt (distToIntVecSq (fun i => x * a i)) < z } *
            ENNReal.ofReal (4 * p * z * Real.exp (-2 * p * z ^ 2)) ∂volume ≤
        ENNReal.ofReal (160 * (1 + 1 / p)) * (1 + ENNReal.ofReal (2 * R) * D⁻¹) := by
    calc ∫⁻ z in Ioo (0 : ℝ) (γ / 2), _
        ≤ ∫⁻ z in Ioo (0 : ℝ) (γ / 2),
            (M : ℝ≥0∞) * ENNReal.ofReal (160 * p * z ^ 2 * Real.exp (-2 * p * z ^ 2)) ∂volume := by
          refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun z hz => ?_)
          have hvol := hsublevel z hz.1 hz.2
          have hmul := mul_le_mul_left hvol (ENNReal.ofReal (4 * p * z * Real.exp (-2 * p * z ^ 2)))
          refine hmul.trans_eq ?_
          rw [mul_assoc, ← ENNReal.ofReal_mul (by linarith [hz.1])]
          congr 2; ring
      _ ≤ ∫⁻ z in Ioi (0 : ℝ),
            (M : ℝ≥0∞) * ENNReal.ofReal (160 * p * z ^ 2 * Real.exp (-2 * p * z ^ 2)) ∂volume :=
          lintegral_mono_set Ioo_subset_Ioi_self
      _ = (M : ℝ≥0∞) * ∫⁻ z in Ioi (0 : ℝ),
            ENNReal.ofReal (160 * p * z ^ 2 * Real.exp (-2 * p * z ^ 2)) ∂volume :=
          lintegral_const_mul' _ _ (ENNReal.natCast_ne_top M)
      _ ≤ (1 + ENNReal.ofReal (2 * R) * D⁻¹) * ENNReal.ofReal (160 * (1 + 1 / p)) :=
          mul_le_mul' hM_le (lintegral_Ioi_sq_exp_le hp)
      _ = ENNReal.ofReal (160 * (1 + 1 / p)) * (1 + ENNReal.ofReal (2 * R) * D⁻¹) := mul_comm _ _
  have hpart2 :
      ∫⁻ z in Ici (γ / 2),
          volume { x ∈ Icc x₁ x₂ | Real.sqrt (distToIntVecSq (fun i => x * a i)) < z } *
            ENNReal.ofReal (4 * p * z * Real.exp (-2 * p * z ^ 2)) ∂volume ≤
        ENNReal.ofReal (R * Real.exp (-p * γ ^ 2 / 2)) := by
    have hIci_eq : volume.restrict (Ici (γ / 2)) = volume.restrict (Ioi (γ / 2)) :=
      Measure.restrict_congr_set Ioi_ae_eq_Ici.symm
    rw [hIci_eq]
    calc ∫⁻ z in Ioi (γ / 2), _
        ≤ ∫⁻ z in Ioi (γ / 2),
            ENNReal.ofReal R * ENNReal.ofReal (4 * p * z * Real.exp (-2 * p * z ^ 2)) ∂volume := by
          refine lintegral_mono fun z => ?_
          refine mul_le_mul_left ?_ _
          have hsub : { x ∈ Icc x₁ x₂ | Real.sqrt (distToIntVecSq (fun i => x * a i)) < z } ⊆ Icc x₁ x₂ :=
            fun _ hx => hx.1
          calc volume { x ∈ Icc x₁ x₂ | Real.sqrt (distToIntVecSq (fun i => x * a i)) < z }
              ≤ volume (Icc x₁ x₂) := measure_mono hsub
            _ = ENNReal.ofReal R := Real.volume_Icc
      _ = ENNReal.ofReal R * ∫⁻ z in Ioi (γ / 2),
            ENNReal.ofReal (4 * p * z * Real.exp (-2 * p * z ^ 2)) ∂volume :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal R * ENNReal.ofReal (Real.exp (-2 * p * (γ / 2) ^ 2)) := by
          rw [lintegral_Ioi_gaussian_deriv hp (by linarith)]
      _ = ENNReal.ofReal (R * Real.exp (-p * γ ^ 2 / 2)) := by
          rw [← ENNReal.ofReal_mul hR0, show -2 * p * (γ / 2) ^ 2 = -p * γ ^ 2 / 2 by ring]
  exact add_le_add hpart1 hpart2

/-! ### Part 3: Proof of Equation (B) (`smallBall_secondMoment_bound`) -/

/-- Second-moment small-ball inequality (Equation (B) of `evidence/proof.md`):
for any nondegenerate centered probability measure `μ` with finite second moment,
there exist `C, c > 0` such that for all `n ≥ 1`, unit `a, v`, and `h, γ > 0`,
`E[(1 + (v · X)²) 1_{|a · X| ≤ h}] ≤ C (h + 1 / D_γ(a) + exp (-c γ²))`. -/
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
  obtain ⟨l, L, hl_pos, hlL, hE_pos⟩ := exists_symmetrized_band_of_nondegenerate μ hnd
  set E : Set (ℝ × ℝ) := { p : ℝ × ℝ | l ≤ |p.1 - p.2| ∧ |p.1 - p.2| ≤ L }
  set p_val : ℝ := ((μ.prod μ) E).toReal
  have hE_ne_top : (μ.prod μ) E ≠ ⊤ := measure_ne_top _ _
  have hp_pos : 0 < p_val := ENNReal.toReal_pos hE_pos.ne' hE_ne_top
  set ν : Measure (ℝ × ℝ) := ((μ.prod μ) E)⁻¹ • (μ.prod μ).restrict E
  have hE_meas : MeasurableSet E := by
    have hcont : Continuous (fun p : ℝ × ℝ => |p.1 - p.2|) :=
      continuous_abs.comp (continuous_fst.sub continuous_snd)
    exact (measurableSet_le measurable_const hcont.measurable).inter
      (measurableSet_le hcont.measurable measurable_const)
  haveI : IsProbabilityMeasure ν := by
    constructor
    simp only [ν, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hE_pos.ne' hE_ne_top
  set σsq : ℝ := ∫ y : ℝ, y ^ 2 ∂μ
  have hσ0 : 0 ≤ σsq := integral_nonneg fun y => sq_nonneg y
  set C₁ : ℝ := 1 + 5 * Real.exp 1 * σsq
  have hC₁_pos : 0 < C₁ := by positivity
  set Cp : ℝ := 160 * (1 + 1 / p_val)
  have hCp_pos : 0 < Cp := by positivity
  -- Pick law-dependent constants `C, c > 0`
  set C : ℝ := (Real.pi ^ 2 / 4) * C₁ * max (2 * Cp / l) (max (4 * Cp) 2)
  set c : ℝ := p_val / 2
  refine ⟨C, c, by positivity, by positivity, ?_⟩
  intro n _hn a v ha hv h γ hh hγ
  set μn : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => μ)
  -- Step 1: Majorize `1_{|a·x| ≤ h}` by `(π²/4) * fejerK ((a·x) / (2h))`
  have h1_int : Integrable (fun x : Fin n → ℝ => 1 + (dotProd v x) ^ 2) μn := by
    have hsq_int : Integrable (fun x : Fin n → ℝ => (dotProd v x) ^ 2) μn := by
      have hexp : (fun x : Fin n → ℝ => (dotProd v x) ^ 2) =
          fun x => ∑ i : Fin n, ∑ j : Fin n, (v i * v j) * (x i * x j) := by
        funext x; unfold dotProd; rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hexp]
      refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
      have hre := Complex.reCLM.integrable_comp (integrable_coord_mul_charE μ h2 h0 a 0 i j)
      have hsimp : (fun x : Fin n → ℝ => (Complex.reCLM (((x i * x j : ℝ) : ℂ) * charE (0 * dotProd a x)))) =
          fun x => x i * x j := by
        funext x; simp [charE_zero]
      rw [hsimp] at hre
      exact hre.const_mul (v i * v j)
    exact (integrable_const 1).add hsq_int
  have hfejer_int : Integrable (fun x : Fin n → ℝ => (1 + (dotProd v x) ^ 2) * fejerK (dotProd a x / (2 * h))) μn := by
    have hcont_K : Continuous (fun x : Fin n → ℝ => fejerK (dotProd a x / (2 * h))) := by
      unfold fejerK fejerF
      have hcont_F : Continuous (fun x : Fin n → ℝ =>
          ∫ u in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), Real.cos (2 * Real.pi * u * (dotProd a x / (2 * h)))) := by
        refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
        show Continuous (fun p : (Fin n → ℝ) × ℝ => Real.cos (2 * Real.pi * p.2 * (dotProd a p.1 / (2 * h))))
        unfold dotProd; fun_prop
      exact hcont_F.pow 2
    refine Integrable.mono' h1_int
      (h1_int.aestronglyMeasurable.mul hcont_K.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (fejerK_nonneg _))]
    have hK1 := fejerK_le_one (dotProd a x / (2 * h))
    nlinarith [sq_nonneg (dotProd v x)]
  have hmaj :
      ∫⁻ x, ENNReal.ofReal (1 + (dotProd v x) ^ 2) ∂(μn.restrict { x | |dotProd a x| ≤ h }) ≤
        ENNReal.ofReal (Real.pi ^ 2 / 4) *
          ENNReal.ofReal (∫ x, (1 + (dotProd v x) ^ 2) * fejerK (dotProd a x / (2 * h)) ∂μn) := by
    rw [ofReal_integral_eq_lintegral_ofReal hfejer_int
      (Eventually.of_forall fun x => mul_nonneg (by positivity) (fejerK_nonneg _)),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hmeas_set : MeasurableSet { x : Fin n → ℝ | |dotProd a x| ≤ h } := by
      have hc : Continuous (fun x : Fin n → ℝ => |dotProd a x|) := by unfold dotProd; fun_prop
      exact measurableSet_le hc.measurable measurable_const
    rw [← lintegral_indicator hmeas_set]
    refine lintegral_mono fun x => ?_
    by_cases hx : |dotProd a x| ≤ h
    · simp only [Set.indicator, mem_setOf_eq, hx, ↓reduceIte]
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hhalf : |dotProd a x / (2 * h)| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos (by positivity : 0 < 2 * h), div_le_iff₀ (by positivity)]
        linarith
      have hKge := fejerK_ge_on_half hhalf
      have hmul : 1 ≤ (Real.pi ^ 2 / 4) * fejerK (dotProd a x / (2 * h)) := by
        have hpi : 0 < Real.pi ^ 2 := by positivity
        have h1 := mul_le_mul_of_nonneg_left hKge (by positivity : 0 ≤ Real.pi ^ 2 / 4)
        have hsimp : Real.pi ^ 2 / 4 * (4 / Real.pi ^ 2) = 1 := by field_simp [Real.pi_ne_zero]
        linarith
      nlinarith [sq_nonneg (dotProd v x)]
    · simp [Set.indicator, hx]
  -- Step 2: Expand `fejerK` via double integral and swap via Fubini
  have hfubini :
      ∫ x, (1 + (dotProd v x) ^ 2) * fejerK (dotProd a x / (2 * h)) ∂μn ≤
        2 * h * C₁ *
          ∫ t in (-(1 / (2 * h)))..(1 / (2 * h)),
            Real.exp (-(∑ j : Fin n, (1 - ‖charFunReal μ (t * a j)‖ ^ 2)) / 4) := by
    -- Express the real integral as the real part of the complex double integral over `Ioc (-1/2) (1/2) × Ioc (-1/2) (1/2)`
    set Ihalf : Set ℝ := Ioc (-(1 / 2 : ℝ)) (1 / 2)
    have hvol_half : volume Ihalf = 1 := by
      simp only [Ihalf, Real.volume_Ioc]; norm_num
    have hcompl :
        ((∫ x, (1 + (dotProd v x) ^ 2) * fejerK (dotProd a x / (2 * h)) ∂μn : ℝ) : ℂ) =
          ∫ p in Ihalf ×ˢ Ihalf,
            (∫ x, (((1 + (dotProd v x) ^ 2 : ℝ) : ℂ) * charE (((p.1 - p.2) / (2 * h)) * dotProd a x)) ∂μn)
            ∂(volume.prod volume) := by
      change Complex.ofRealCLM (∫ x, (1 + (dotProd v x) ^ 2) * fejerK (dotProd a x / (2 * h)) ∂μn) = _
      rw [← Complex.ofRealCLM.integral_comp_comm hfejer_int]
      simp only [Complex.ofRealCLM_apply]
      have hpt_x : ∀ x : Fin n → ℝ,
          (((1 + (dotProd v x) ^ 2) * fejerK (dotProd a x / (2 * h)) : ℝ) : ℂ) =
            ∫ p in Ihalf ×ˢ Ihalf,
              (((1 + (dotProd v x) ^ 2 : ℝ) : ℂ) * charE (((p.1 - p.2) / (2 * h)) * dotProd a x))
              ∂(volume.prod volume) := by
        intro x
        rw [Complex.ofReal_mul, fejerK_eq_double_integral (dotProd a x / (2 * h))]
        have hle12 : (-(1 / 2 : ℝ)) ≤ 1 / 2 := by norm_num
        simp_rw [intervalIntegral.integral_of_le hle12]
        rw [← Measure.prod_restrict]
        have hint_p : Integrable (fun p : ℝ × ℝ => charE ((p.1 - p.2) * (dotProd a x / (2 * h))))
            ((volume.restrict Ihalf).prod (volume.restrict Ihalf)) := by
          haveI : IsFiniteMeasure (volume.restrict Ihalf) :=
            ⟨by simp [hvol_half]⟩
          refine Integrable.of_bound
            (continuous_charE.comp ((continuous_fst.sub continuous_snd).mul continuous_const)).aestronglyMeasurable
            1 (Eventually.of_forall fun p => by simp [charE_norm])
        rw [← integral_prod _ hint_p, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        try dsimp only; congr 2; ring
      simp_rw [hpt_x]
      haveI : IsFiniteMeasure (volume.restrict Ihalf) := ⟨by simp [hvol_half]⟩
      rw [← Measure.prod_restrict]
      have hint_joint : Integrable (Function.uncurry fun (x : Fin n → ℝ) (p : ℝ × ℝ) =>
          (((1 + (dotProd v x) ^ 2 : ℝ) : ℂ) * charE (((p.1 - p.2) / (2 * h)) * dotProd a x)))
          (μn.prod ((volume.restrict Ihalf).prod (volume.restrict Ihalf))) := by
        have hm : AEStronglyMeasurable (Function.uncurry fun (x : Fin n → ℝ) (p : ℝ × ℝ) =>
            (((1 + (dotProd v x) ^ 2 : ℝ) : ℂ) * charE (((p.1 - p.2) / (2 * h)) * dotProd a x)))
            (μn.prod ((volume.restrict Ihalf).prod (volume.restrict Ihalf))) := by
          have hc : Continuous (fun q : (Fin n → ℝ) × (ℝ × ℝ) =>
              (((1 + (dotProd v q.1) ^ 2 : ℝ) : ℂ) * charE (((q.2.1 - q.2.2) / (2 * h)) * dotProd a q.1))) := by
            unfold dotProd; fun_prop
          exact hc.aestronglyMeasurable
        have hdom : Integrable (fun q : (Fin n → ℝ) × (ℝ × ℝ) => 1 + (dotProd v q.1) ^ 2)
            (μn.prod ((volume.restrict Ihalf).prod (volume.restrict Ihalf))) := by
          simpa using h1_int.mul_prod
            (integrable_const (1 : ℝ) (μ := (volume.restrict Ihalf).prod (volume.restrict Ihalf)))
        refine Integrable.mono' hdom hm (Eventually.of_forall fun q => ?_)
        simp only [Function.uncurry, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity : 0 ≤ 1 + (dotProd v q.1) ^ 2), charE_norm, mul_one]
        exact le_rfl
      exact integral_integral_swap hint_joint
    have hle_norm :
        ∫ x, (1 + (dotProd v x) ^ 2) * fejerK (dotProd a x / (2 * h)) ∂μn ≤
          ∫ p in Ihalf ×ˢ Ihalf,
            C₁ * Real.exp (-(∑ j : Fin n, (1 - ‖charFunReal μ (((p.1 - p.2) / (2 * h)) * a j)‖ ^ 2)) / 4)
            ∂(volume.prod volume) := by
      have hre_le :
          ∫ x, (1 + (dotProd v x) ^ 2) * fejerK (dotProd a x / (2 * h)) ∂μn ≤
            ‖((∫ x, (1 + (dotProd v x) ^ 2) * fejerK (dotProd a x / (2 * h)) ∂μn : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
      refine hre_le.trans ?_
      rw [hcompl]
      haveI : IsFiniteMeasure (volume.restrict Ihalf) := ⟨by simp [hvol_half]⟩
      have hcont_phi : ∀ j : Fin n, Continuous (fun t : ℝ => charFunReal μ (t * a j)) := by
        intro j
        unfold charFunReal
        refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
        · intro t; exact (continuous_charE.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
        · intro t; exact Eventually.of_forall fun x => by simp [charE_norm]
        · exact Eventually.of_forall fun x =>
            continuous_charE.comp ((continuous_id.mul continuous_const).mul continuous_const)
      have hcont_rhs : Continuous (fun p : ℝ × ℝ =>
          C₁ * Real.exp (-(∑ j : Fin n, (1 - ‖charFunReal μ (((p.1 - p.2) / (2 * h)) * a j)‖ ^ 2)) / 4)) := by
        refine continuous_const.mul (Real.continuous_exp.comp ((Continuous.neg ?_).div_const 4))
        refine continuous_finsetSum Finset.univ fun j _ => ?_
        refine continuous_const.sub (((hcont_phi j).comp
          ((continuous_fst.sub continuous_snd).div_const (2 * h))).norm.pow 2)
      have hint_rhs : Integrable (fun p : ℝ × ℝ =>
          C₁ * Real.exp (-(∑ j : Fin n, (1 - ‖charFunReal μ (((p.1 - p.2) / (2 * h)) * a j)‖ ^ 2)) / 4))
          ((volume.prod volume).restrict (Ihalf ×ˢ Ihalf)) := by
        rw [← Measure.prod_restrict]
        refine Integrable.of_bound hcont_rhs.aestronglyMeasurable C₁ (Eventually.of_forall fun p => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC₁_pos.le (Real.exp_pos _).le)]
        have hU0 : 0 ≤ ∑ j : Fin n, (1 - ‖charFunReal μ (((p.1 - p.2) / (2 * h)) * a j)‖ ^ 2) :=
          Finset.sum_nonneg fun j _ => one_sub_norm_sq_charFunReal_nonneg μ _
        have : Real.exp (-(∑ j : Fin n, (1 - ‖charFunReal μ (((p.1 - p.2) / (2 * h)) * a j)‖ ^ 2)) / 4) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith)
        nlinarith
      calc ‖∫ p in Ihalf ×ˢ Ihalf, _ ∂(volume.prod volume)‖
          ≤ ∫ p in Ihalf ×ˢ Ihalf,
              ‖∫ x, (((1 + (dotProd v x) ^ 2 : ℝ) : ℂ) * charE (((p.1 - p.2) / (2 * h)) * dotProd a x)) ∂μn‖
              ∂(volume.prod volume) := norm_integral_le_integral_norm _
        _ ≤ ∫ p in Ihalf ×ˢ Ihalf,
              C₁ * Real.exp (-(∑ j : Fin n, (1 - ‖charFunReal μ (((p.1 - p.2) / (2 * h)) * a j)‖ ^ 2)) / 4)
              ∂(volume.prod volume) := by
            have hnorm_int : Integrable (fun p : ℝ × ℝ =>
                ‖∫ x, (((1 + (dotProd v x) ^ 2 : ℝ) : ℂ) * charE (((p.1 - p.2) / (2 * h)) * dotProd a x)) ∂μn‖)
                ((volume.prod volume).restrict (Ihalf ×ˢ Ihalf)) := by
              refine hint_rhs.mono' ?_ (Eventually.of_forall fun p => ?_)
              · have hcont_inner : Continuous (fun p : ℝ × ℝ =>
                    ∫ x, (((1 + (dotProd v x) ^ 2 : ℝ) : ℂ) * charE (((p.1 - p.2) / (2 * h)) * dotProd a x)) ∂μn) := by
                  refine continuous_of_dominated (bound := fun x => 1 + (dotProd v x) ^ 2) ?_ ?_ h1_int ?_
                  · intro p; exact (integrable_weighted_charE μ h2 h0 a v _).aestronglyMeasurable
                  · intro p; exact Eventually.of_forall fun x => by
                      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                        abs_of_nonneg (by positivity : 0 ≤ 1 + (dotProd v x) ^ 2), charE_norm, mul_one]
                      exact le_rfl
                  · exact Eventually.of_forall fun x =>
                      continuous_const.mul (continuous_charE.comp
                        (((continuous_fst.sub continuous_snd).div_const (2 * h)).mul continuous_const))
                exact hcont_inner.norm.aestronglyMeasurable
              · rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
                exact weighted_charFun_bound μ h2 h0 a v hv _
            exact integral_mono hnorm_int hint_rhs fun p => weighted_charFun_bound μ h2 h0 a v hv _
    refine hle_norm.trans ?_
    -- Change variable `t = (u - w) / (2h)` for each `w ∈ Ihalf`
    set g_t : ℝ → ℝ := fun t =>
      Real.exp (-(∑ j : Fin n, (1 - ‖charFunReal μ (t * a j)‖ ^ 2)) / 4)
    have hcont_g : Continuous g_t := by
      have hcont_phi : ∀ j : Fin n, Continuous (fun t : ℝ => charFunReal μ (t * a j)) := by
        intro j; unfold charFunReal
        refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
        · intro t; exact (continuous_charE.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
        · intro t; exact Eventually.of_forall fun x => by simp [charE_norm]
        · exact Eventually.of_forall fun x =>
            continuous_charE.comp ((continuous_id.mul continuous_const).mul continuous_const)
      refine Real.continuous_exp.comp ((Continuous.neg ?_).div_const 4)
      exact continuous_finsetSum Finset.univ fun j _ =>
        continuous_const.sub ((hcont_phi j).norm.pow 2)
    haveI : IsFiniteMeasure (volume.restrict Ihalf) := ⟨by simp [hvol_half]⟩
    rw [← Measure.prod_restrict, integral_prod_symm]
    · have hinner : ∀ w ∈ Ihalf,
          ∫ u in Ihalf, C₁ * g_t ((u - w) / (2 * h)) ≤
            2 * h * C₁ * ∫ t in (-(1 / (2 * h)))..(1 / (2 * h)), g_t t := by
        intro w hw
        have hw_le : -(1 / 2 : ℝ) ≤ w ∧ w ≤ 1 / 2 := ⟨hw.1.le, hw.2⟩
        rw [integral_const_mul, ← intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)]
        have hshift :
            ∫ u in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), g_t ((u - w) / (2 * h)) =
              2 * h * ∫ t in ((-(1 / 2 : ℝ) - w) / (2 * h))..((1 / 2 - w) / (2 * h)), g_t t := by
          have h1 :
              ∫ u in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), g_t ((u - w) / (2 * h)) =
                ∫ s in (-(1 / 2 : ℝ) - w)..(1 / 2 - w), g_t (s / (2 * h)) :=
            intervalIntegral.integral_comp_sub_right (fun s => g_t (s / (2 * h))) w
          rw [h1]
          have hinv : (2 * h)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
          have h2 := intervalIntegral.integral_comp_mul_right
            (f := g_t) (a := -(1 / 2 : ℝ) - w) (b := 1 / 2 - w) (c := (2 * h)⁻¹) hinv
          have hrewrite :
              ∫ s in (-(1 / 2 : ℝ) - w)..(1 / 2 - w), g_t (s / (2 * h)) =
                ∫ s in (-(1 / 2 : ℝ) - w)..(1 / 2 - w), g_t (s * (2 * h)⁻¹) := by
            refine intervalIntegral.integral_congr fun s _ => by rw [div_eq_mul_inv]
          rw [hrewrite, h2]
          simp only [inv_inv, ← div_eq_mul_inv, smul_eq_mul]
        rw [hshift]
        have hsub_le :
            ∫ t in ((-(1 / 2 : ℝ) - w) / (2 * h))..((1 / 2 - w) / (2 * h)), g_t t ≤
              ∫ t in (-(1 / (2 * h)))..(1 / (2 * h)), g_t t := by
          have ha1 : -(1 / (2 * h)) ≤ (-(1 / 2 : ℝ) - w) / (2 * h) := by
            rw [← neg_div, div_le_div_iff_of_pos_right (by positivity : 0 < 2 * h)]
            linarith
          have ha2 : (-(1 / 2 : ℝ) - w) / (2 * h) ≤ (1 / 2 - w) / (2 * h) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
          have ha3 : (1 / 2 - w) / (2 * h) ≤ 1 / (2 * h) := by
            rw [div_le_div_iff_of_pos_right (by positivity : 0 < 2 * h)]
            linarith
          rw [intervalIntegral.integral_of_le ha2,
            intervalIntegral.integral_of_le (ha1.trans (ha2.trans ha3))]
          refine setIntegral_mono_set
            (hcont_g.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self)
            (Eventually.of_forall fun t => (Real.exp_pos _).le)
            (Eventually.of_forall (Ioc_subset_Ioc ha1 ha3))
        calc C₁ * (2 * h * ∫ t in ((-(1 / 2 : ℝ) - w) / (2 * h))..((1 / 2 - w) / (2 * h)), g_t t)
            = 2 * h * C₁ * ∫ t in ((-(1 / 2 : ℝ) - w) / (2 * h))..((1 / 2 - w) / (2 * h)), g_t t := by ring
          _ ≤ 2 * h * C₁ * ∫ t in (-(1 / (2 * h)))..(1 / (2 * h)), g_t t :=
              mul_le_mul_of_nonneg_left hsub_le (by positivity)
      calc ∫ w in Ihalf, ∫ u in Ihalf, C₁ * g_t ((u - w) / (2 * h))
          ≤ ∫ _ in Ihalf, (2 * h * C₁ * ∫ t in (-(1 / (2 * h)))..(1 / (2 * h)), g_t t) := by
            refine setIntegral_mono_on ?_ (integrable_const _) measurableSet_Ioc hinner
            have hcont_w : Continuous (fun w : ℝ => ∫ u in Ihalf, C₁ * g_t ((u - w) / (2 * h))) := by
              have hrewrite : (fun w : ℝ => ∫ u in Ihalf, C₁ * g_t ((u - w) / (2 * h))) =
                  fun w => ∫ u in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), C₁ * g_t ((u - w) / (2 * h)) := by
                funext w; exact (intervalIntegral.integral_of_le (by norm_num)).symm
              rw [hrewrite]
              refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
              show Continuous (fun p : ℝ × ℝ => C₁ * g_t ((p.2 - p.1) / (2 * h)))
              exact continuous_const.mul (hcont_g.comp
                ((continuous_snd.sub continuous_fst).div_const (2 * h)))
            exact hcont_w.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self
        _ = 2 * h * C₁ * ∫ t in (-(1 / (2 * h)))..(1 / (2 * h)), g_t t := by
            rw [setIntegral_const, measureReal_def, hvol_half, ENNReal.toReal_one, one_smul]
    · refine Integrable.of_bound
        (continuous_const.mul (hcont_g.comp
          ((continuous_fst.sub continuous_snd).div_const (2 * h)))).aestronglyMeasurable
        C₁ (Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC₁_pos.le (Real.exp_pos _).le)]
      have hU0 : 0 ≤ ∑ j : Fin n, (1 - ‖charFunReal μ (((p.1 - p.2) / (2 * h)) * a j)‖ ^ 2) :=
        Finset.sum_nonneg fun j _ => one_sub_norm_sq_charFunReal_nonneg μ _
      have : g_t ((p.1 - p.2) / (2 * h)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith
  -- Step 3: Apply symmetrization + Jensen, swap `dt` and `dν`, change variable `x = t (q.1 - q.2)`,
  -- and apply Equation (D) (`lintegral_exp_dist_Icc_bound`).
  have hstep3 :
      ENNReal.ofReal (2 * h * C₁ *
        ∫ t in (-(1 / (2 * h)))..(1 / (2 * h)),
          Real.exp (-(∑ j : Fin n, (1 - ‖charFunReal μ (t * a j)‖ ^ 2)) / 4)) ≤
        ENNReal.ofReal C₁ *
          ENNReal.ofReal (max (2 * Cp / l) (max (4 * Cp) 2)) *
            (ENNReal.ofReal h + (essentialLCD γ a)⁻¹ + ENNReal.ofReal (Real.exp (-c * γ ^ 2))) := by
    set It : Set ℝ := Icc (-(1 / (2 * h))) (1 / (2 * h))
    have ht_le : -(1 / (2 * h)) ≤ 1 / (2 * h) := by linarith [div_pos one_pos (by positivity : 0 < 2 * h)]
    have hIt_eq :
        ENNReal.ofReal (∫ t in (-(1 / (2 * h)))..(1 / (2 * h)),
            Real.exp (-(∑ j : Fin n, (1 - ‖charFunReal μ (t * a j)‖ ^ 2)) / 4)) ≤
          ∫⁻ q : ℝ × ℝ,
            ∫⁻ t in It,
              ENNReal.ofReal (Real.exp (-2 * p_val * distToIntVecSq (fun j => t * (q.1 - q.2) * a j)))
              ∂volume ∂ν := by
      rw [intervalIntegral.integral_of_le ht_le]
      have hcont_g : Continuous (fun t : ℝ =>
          Real.exp (-(∑ j : Fin n, (1 - ‖charFunReal μ (t * a j)‖ ^ 2)) / 4)) := by
        have hcont_phi : ∀ j : Fin n, Continuous (fun t : ℝ => charFunReal μ (t * a j)) := by
          intro j; unfold charFunReal
          refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
          · intro t; exact (continuous_charE.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
          · intro t; exact Eventually.of_forall fun x => by simp [charE_norm]
          · exact Eventually.of_forall fun x =>
              continuous_charE.comp ((continuous_id.mul continuous_const).mul continuous_const)
        refine Real.continuous_exp.comp ((Continuous.neg ?_).div_const 4)
        exact continuous_finsetSum Finset.univ fun j _ =>
          continuous_const.sub ((hcont_phi j).norm.pow 2)
      rw [ofReal_integral_eq_lintegral_ofReal
        (hcont_g.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self)
        (Eventually.of_forall fun t => (Real.exp_pos _).le)]
      have hsub_t :
          ∫⁻ t in Ioc (-(1 / (2 * h))) (1 / (2 * h)),
              ENNReal.ofReal (Real.exp (-(∑ j : Fin n, (1 - ‖charFunReal μ (t * a j)‖ ^ 2)) / 4)) ∂volume ≤
            ∫⁻ t in It,
              ∫⁻ q : ℝ × ℝ,
                ENNReal.ofReal (Real.exp (-2 * p_val * distToIntVecSq (fun j => t * (q.1 - q.2) * a j)))
                ∂ν ∂volume := by
        refine (lintegral_mono_set Ioc_subset_Icc_self).trans (lintegral_mono fun t => ?_)
        have hj := exp_neg_U_div_four_le_symmetrized μ rfl hE_pos a t
        have hint_q : Integrable (fun q : ℝ × ℝ =>
            Real.exp (-2 * p_val * distToIntVecSq (fun j => t * (q.1 - q.2) * a j))) ν := by
          have hm : Measurable (fun q : ℝ × ℝ => distToIntVecSq (fun j => t * (q.1 - q.2) * a j)) := by
            unfold distToIntVecSq euclidNormSq
            refine Finset.measurable_sum Finset.univ fun j _ => ?_
            have h1 : Measurable (fun q : ℝ × ℝ => t * (q.1 - q.2) * a j) := by fun_prop
            exact (h1.sub (measurable_round_real.comp h1)).pow_const 2
          refine Integrable.of_bound
            (Real.continuous_exp.measurable.comp (hm.const_mul (-2 * p_val))).aestronglyMeasurable
            1 (Eventually.of_forall fun q => by
              rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
              exact Real.exp_le_one_iff.mpr (by nlinarith [distToIntVecSq_nonneg (fun j => t * (q.1 - q.2) * a j)]))
        refine (ENNReal.ofReal_le_ofReal hj).trans_eq ?_
        exact ofReal_integral_eq_lintegral_ofReal hint_q (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      refine hsub_t.trans_eq ?_
      have hmeas_tq :
          AEMeasurable (Function.uncurry fun (t : ℝ) (q : ℝ × ℝ) =>
            ENNReal.ofReal (Real.exp (-2 * p_val * distToIntVecSq (fun j => t * (q.1 - q.2) * a j))))
            ((volume.restrict It).prod ν) := by
        have hm : Measurable (fun p_tq : ℝ × (ℝ × ℝ) =>
            distToIntVecSq (fun j => p_tq.1 * (p_tq.2.1 - p_tq.2.2) * a j)) := by
          unfold distToIntVecSq euclidNormSq
          refine Finset.measurable_sum Finset.univ fun j _ => ?_
          have h1 : Measurable (fun p_tq : ℝ × (ℝ × ℝ) => p_tq.1 * (p_tq.2.1 - p_tq.2.2) * a j) := by fun_prop
          exact (h1.sub (measurable_round_real.comp h1)).pow_const 2
        exact (ENNReal.continuous_ofReal.measurable.comp
          (Real.continuous_exp.measurable.comp (hm.const_mul (-2 * p_val)))).aemeasurable
      exact lintegral_lintegral_swap hmeas_tq
    -- For every `q ∈ E`, change variable `x = t * (q.1 - q.2)` and apply `lintegral_exp_dist_Icc_bound`
    have hfor_q : ∀ q ∈ E,
        ENNReal.ofReal (2 * h) *
          ∫⁻ t in It,
            ENNReal.ofReal (Real.exp (-2 * p_val * distToIntVecSq (fun j => t * (q.1 - q.2) * a j)))
            ∂volume ≤
          ENNReal.ofReal (max (2 * Cp / l) (max (4 * Cp) 2)) *
            (ENNReal.ofReal h + (essentialLCD γ a)⁻¹ + ENNReal.ofReal (Real.exp (-c * γ ^ 2))) := by
      intro q hq
      set y : ℝ := q.1 - q.2
      have hy_ge_l : l ≤ |y| := hq.1
      have hy_pos : 0 < |y| := hl_pos.trans_le hy_ge_l
      have hy_ne : y ≠ 0 := abs_pos.mp hy_pos
      -- Change variable `x = t * |y|` (using `distToIntVecSq_neg` if `y < 0`)
      have hscale :
          ∫⁻ t in It,
              ENNReal.ofReal (Real.exp (-2 * p_val * distToIntVecSq (fun j => t * y * a j))) ∂volume =
            ENNReal.ofReal (|y|⁻¹) *
              ∫⁻ x in Icc (-(|y| / (2 * h))) (|y| / (2 * h)),
                ENNReal.ofReal (Real.exp (-2 * p_val * distToIntVecSq (fun j => x * a j))) ∂volume := by
        have hmeas_d : Measurable (fun x : ℝ => distToIntVecSq (fun j => x * a j)) := by
          unfold distToIntVecSq euclidNormSq
          refine Finset.measurable_sum Finset.univ fun j _ => ?_
          have h1 : Measurable (fun x : ℝ => x * a j) := by fun_prop
          exact (h1.sub (measurable_round_real.comp h1)).pow_const 2
        have hsymm : ∀ t : ℝ,
            distToIntVecSq (fun j => t * y * a j) = distToIntVecSq (fun j => (t * |y|) * a j) := by
          intro t
          by_cases hy0 : 0 ≤ y
          · rw [abs_of_nonneg hy0]
          · push Not at hy0
            rw [abs_of_neg hy0, ← distToIntVecSq_neg (fun j => t * y * a j)]
            congr 1; funext j; ring
        simp_rw [hsymm]
        have hint1 : IntegrableOn (fun t : ℝ =>
            Real.exp (-2 * p_val * distToIntVecSq (fun j => (t * |y|) * a j))) It volume := by
          refine Integrable.of_bound
            (Real.continuous_exp.measurable.comp
              ((hmeas_d.comp (continuous_id.mul continuous_const).measurable).const_mul (-2 * p_val))).aestronglyMeasurable
            1 (Eventually.of_forall fun t => by
              rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
              exact Real.exp_le_one_iff.mpr (by nlinarith [distToIntVecSq_nonneg (fun j => (t * |y|) * a j)]))
        have hint2 : IntegrableOn (fun x : ℝ =>
            Real.exp (-2 * p_val * distToIntVecSq (fun j => x * a j)))
            (Icc (-(|y| / (2 * h))) (|y| / (2 * h))) volume := by
          refine Integrable.of_bound
            (Real.continuous_exp.measurable.comp (hmeas_d.const_mul (-2 * p_val))).aestronglyMeasurable
            1 (Eventually.of_forall fun x => by
              rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
              exact Real.exp_le_one_iff.mpr (by nlinarith [distToIntVecSq_nonneg (fun j => x * a j)]))
        rw [← ofReal_integral_eq_lintegral_ofReal hint1 (Eventually.of_forall fun _ => (Real.exp_pos _).le),
          ← ofReal_integral_eq_lintegral_ofReal hint2 (Eventually.of_forall fun _ => (Real.exp_pos _).le),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hIcc1 : ∫ t in It, Real.exp (-2 * p_val * distToIntVecSq (fun j => (t * |y|) * a j)) =
            ∫ t in (-(1 / (2 * h)))..(1 / (2 * h)),
              Real.exp (-2 * p_val * distToIntVecSq (fun j => (t * |y|) * a j)) := by
          rw [intervalIntegral.integral_of_le ht_le, Measure.restrict_congr_set Ioc_ae_eq_Icc]
        have hIcc2 : ∫ x in Icc (-(|y| / (2 * h))) (|y| / (2 * h)),
              Real.exp (-2 * p_val * distToIntVecSq (fun j => x * a j)) =
            ∫ x in (-(|y| / (2 * h)))..(|y| / (2 * h)),
              Real.exp (-2 * p_val * distToIntVecSq (fun j => x * a j)) := by
          rw [intervalIntegral.integral_of_le (by linarith [div_pos hy_pos (by positivity : 0 < 2 * h)]),
            Measure.restrict_congr_set Ioc_ae_eq_Icc]
        rw [hIcc1, hIcc2]
        have hcomp := intervalIntegral.integral_comp_mul_right
          (f := fun x => Real.exp (-2 * p_val * distToIntVecSq (fun j => x * a j)))
          (a := -(1 / (2 * h))) (b := 1 / (2 * h)) (c := |y|) hy_pos.ne'
        simpa only [smul_eq_mul, show -(1 / (2 * h)) * |y| = -(|y| / (2 * h)) by ring,
          show 1 / (2 * h) * |y| = |y| / (2 * h) by ring] using hcomp
      rw [hscale, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      have hD_bd := lintegral_exp_dist_Icc_bound ha hp_pos hγ
        (by linarith [div_pos hy_pos (by positivity : 0 < 2 * h)] : -(|y| / (2 * h)) ≤ |y| / (2 * h))
      have hR_eq : |y| / (2 * h) - -(|y| / (2 * h)) = |y| / h := by ring
      dsimp only at hD_bd
      rw [hR_eq] at hD_bd
      have hmul_bd := mul_le_mul_right hD_bd (ENNReal.ofReal (2 * h * |y|⁻¹))
      refine hmul_bd.trans ?_
      set M_c : ℝ := max (2 * Cp / l) (max (4 * Cp) 2)
      have hMc1 : 2 * Cp / l ≤ M_c := le_max_left _ _
      have hMc2 : 4 * Cp ≤ M_c := (le_max_left _ _).trans (le_max_right _ _)
      have hMc3 : 2 ≤ M_c := (le_max_right _ _).trans (le_max_right _ _)
      have hlhs :
          ENNReal.ofReal (2 * h * |y|⁻¹) *
            (ENNReal.ofReal Cp * (1 + ENNReal.ofReal (2 * (|y| / h)) * (essentialLCD γ a)⁻¹) +
             ENNReal.ofReal (|y| / h * Real.exp (-p_val * γ ^ 2 / 2))) =
          ENNReal.ofReal (2 * h * |y|⁻¹ * Cp) +
            ENNReal.ofReal (2 * h * |y|⁻¹ * Cp) * (ENNReal.ofReal (2 * (|y| / h)) * (essentialLCD γ a)⁻¹) +
            ENNReal.ofReal (2 * h * |y|⁻¹ * (|y| / h * Real.exp (-p_val * γ ^ 2 / 2))) := by
        rw [mul_add (ENNReal.ofReal Cp), mul_one,
          mul_add (ENNReal.ofReal (2 * h * |y|⁻¹)),
          mul_add (ENNReal.ofReal (2 * h * |y|⁻¹)),
          ← mul_assoc (ENNReal.ofReal (2 * h * |y|⁻¹)) (ENNReal.ofReal Cp),
          ← ENNReal.ofReal_mul (p := 2 * h * |y|⁻¹) (q := Cp) (by positivity),
          ← ENNReal.ofReal_mul (p := 2 * h * |y|⁻¹)
            (q := |y| / h * Real.exp (-p_val * γ ^ 2 / 2)) (by positivity)]
      have hrhs :
          ENNReal.ofReal M_c *
            (ENNReal.ofReal h + (essentialLCD γ a)⁻¹ + ENNReal.ofReal (Real.exp (-c * γ ^ 2))) =
          ENNReal.ofReal M_c * ENNReal.ofReal h + ENNReal.ofReal M_c * (essentialLCD γ a)⁻¹ +
            ENNReal.ofReal M_c * ENNReal.ofReal (Real.exp (-c * γ ^ 2)) := by
        rw [mul_add (ENNReal.ofReal M_c), mul_add (ENNReal.ofReal M_c)]
      rw [hlhs, hrhs]
      have ht1 : ENNReal.ofReal (2 * h * |y|⁻¹ * Cp) ≤ ENNReal.ofReal M_c * ENNReal.ofReal h := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hinv : |y|⁻¹ ≤ l⁻¹ := inv_anti₀ hl_pos hy_ge_l
        have h1 : 2 * Cp * |y|⁻¹ ≤ 2 * Cp / l := by
          rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hinv (by positivity)
        have h2 : 2 * Cp * |y|⁻¹ ≤ M_c := h1.trans hMc1
        nlinarith
      have ht2 :
          ENNReal.ofReal (2 * h * |y|⁻¹ * Cp) * (ENNReal.ofReal (2 * (|y| / h)) * (essentialLCD γ a)⁻¹) ≤
            ENNReal.ofReal M_c * (essentialLCD γ a)⁻¹ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        have hsimp : 2 * h * |y|⁻¹ * Cp * (2 * (|y| / h)) = 4 * Cp := by
          field_simp [hh.ne', hy_pos.ne']; ring
        linarith
      have ht3 :
          ENNReal.ofReal (2 * h * |y|⁻¹ * (|y| / h * Real.exp (-p_val * γ ^ 2 / 2))) ≤
            ENNReal.ofReal M_c * ENNReal.ofReal (Real.exp (-c * γ ^ 2)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hsimp : 2 * h * |y|⁻¹ * (|y| / h * Real.exp (-p_val * γ ^ 2 / 2)) =
            2 * Real.exp (-c * γ ^ 2) := by
          have hexp : -p_val * γ ^ 2 / 2 = -c * γ ^ 2 := by dsimp [c]; ring
          rw [hexp]; field_simp [hh.ne', hy_pos.ne']
        rw [hsimp]
        exact mul_le_mul_of_nonneg_right hMc3 (Real.exp_pos _).le
      exact add_le_add (add_le_add ht1 ht2) ht3
    have hprod_mul :
        ENNReal.ofReal (2 * h * C₁ *
          ∫ t in (-(1 / (2 * h)))..(1 / (2 * h)),
            Real.exp (-(∑ j : Fin n, (1 - ‖charFunReal μ (t * a j)‖ ^ 2)) / 4)) =
        ENNReal.ofReal C₁ * (ENNReal.ofReal (2 * h) *
          ENNReal.ofReal (∫ t in (-(1 / (2 * h)))..(1 / (2 * h)),
            Real.exp (-(∑ j : Fin n, (1 - ‖charFunReal μ (t * a j)‖ ^ 2)) / 4))) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC₁_pos.le]
      congr 1; ring
    rw [hprod_mul, mul_assoc (ENNReal.ofReal C₁)]
    refine mul_le_mul_right ?_ (ENNReal.ofReal C₁)
    calc ENNReal.ofReal (2 * h) * ENNReal.ofReal (∫ t in (-(1 / (2 * h)))..(1 / (2 * h)), _)
        ≤ ENNReal.ofReal (2 * h) *
            ∫⁻ q : ℝ × ℝ,
              ∫⁻ t in It,
                ENNReal.ofReal (Real.exp (-2 * p_val * distToIntVecSq (fun j => t * (q.1 - q.2) * a j)))
                ∂volume ∂ν := mul_le_mul_right hIt_eq _
      _ = ∫⁻ q : ℝ × ℝ,
            ENNReal.ofReal (2 * h) *
              ∫⁻ t in It,
                ENNReal.ofReal (Real.exp (-2 * p_val * distToIntVecSq (fun j => t * (q.1 - q.2) * a j)))
                ∂volume ∂ν := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ∫⁻ _ : ℝ × ℝ,
            ENNReal.ofReal (max (2 * Cp / l) (max (4 * Cp) 2)) *
              (ENNReal.ofReal h + (essentialLCD γ a)⁻¹ + ENNReal.ofReal (Real.exp (-c * γ ^ 2))) ∂ν := by
            have hae_E : ∀ᵐ q ∂ν, q ∈ E := by
              simp only [ν]
              exact Measure.ae_smul_measure (ae_restrict_mem hE_meas) _
            exact lintegral_mono_ae (hae_E.mono hfor_q)
      _ = ENNReal.ofReal (max (2 * Cp / l) (max (4 * Cp) 2)) *
            (ENNReal.ofReal h + (essentialLCD γ a)⁻¹ + ENNReal.ofReal (Real.exp (-c * γ ^ 2))) := by
            simp
  calc ∫⁻ x, ENNReal.ofReal (1 + (dotProd v x) ^ 2) ∂(μn.restrict { x | |dotProd a x| ≤ h })
      ≤ ENNReal.ofReal (Real.pi ^ 2 / 4) *
          ENNReal.ofReal (∫ x, (1 + (dotProd v x) ^ 2) * fejerK (dotProd a x / (2 * h)) ∂μn) := hmaj
    _ ≤ ENNReal.ofReal (Real.pi ^ 2 / 4) *
          ENNReal.ofReal (2 * h * C₁ *
            ∫ t in (-(1 / (2 * h)))..(1 / (2 * h)),
              Real.exp (-(∑ j : Fin n, (1 - ‖charFunReal μ (t * a j)‖ ^ 2)) / 4)) :=
        mul_le_mul_right (ENNReal.ofReal_le_ofReal hfubini) _
    _ ≤ ENNReal.ofReal (Real.pi ^ 2 / 4) *
          (ENNReal.ofReal C₁ * ENNReal.ofReal (max (2 * Cp / l) (max (4 * Cp) 2)) *
            (ENNReal.ofReal h + (essentialLCD γ a)⁻¹ + ENNReal.ofReal (Real.exp (-c * γ ^ 2)))) :=
        mul_le_mul_right hstep3 _
    _ = ENNReal.ofReal C *
          (ENNReal.ofReal h + (essentialLCD γ a)⁻¹ + ENNReal.ofReal (Real.exp (-c * γ ^ 2))) := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]

end KrishnapurSarkarAnticoncentration
