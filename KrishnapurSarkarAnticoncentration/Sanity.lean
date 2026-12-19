/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Challenge

/-!
# Specification Sanity Checks for `KrishnapurSarkarAnticoncentration`

This module imports ONLY `Challenge` and provides:
1. Six Hypothesis-Satisfiability Witnesses (`*_nonvacuous`), one for each compared
   theorem in `comparator.json` with leading binders (6 of 7; `symmetricPowerLaw_refutes_conjecture`
   has 0 leading binders).
2. Twenty affirmative and negative sanity tests (10 positive, 10 negative) covering all
   nine project-local definitions in `Challenge.lean`.
-/

@[expose] public section

open scoped ENNReal MeasureTheory
open MeasureTheory ProbabilityTheory Set

namespace KrishnapurSarkarAnticoncentration.Sanity

/-! ### Helper Witness Measures -/

/-- Symmetric Rademacher law `(1/2) δ_{-1} + (1/2) δ_{1}`. -/
noncomputable def rademacher : Measure ℝ :=
  ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (-1 : ℝ) +
    ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (1 : ℝ)

/-- Shifted two-point law `(1/2) δ_{0} + (1/2) δ_{2}` (nondegenerate with mean `1 ≠ 0`). -/
noncomputable def shiftedRademacher : Measure ℝ :=
  ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (0 : ℝ) +
    ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (2 : ℝ)

private lemma rademacher_isProb : IsProbabilityMeasure rademacher := by
  constructor
  simp only [rademacher, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private lemma shiftedRademacher_isProb : IsProbabilityMeasure shiftedRademacher := by
  constructor
  simp only [shiftedRademacher, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ,
    mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private lemma rademacher_isNondegenerate : IsNondegenerate rademacher := by
  intro c
  unfold rademacher
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton c),
    Measure.dirac_apply' _ (measurableSet_singleton c)]
  have hhalf_lt : ENNReal.ofReal (1 / 2 : ℝ) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
  by_cases h1 : (-1 : ℝ) ∈ ({c} : Set ℝ)
  · have hne : (1 : ℝ) ∉ ({c} : Set ℝ) := by
      simp only [Set.mem_singleton_iff] at h1 ⊢; linarith
    simp only [Set.indicator_of_mem h1, Set.indicator_of_notMem hne, Pi.one_apply, mul_one,
      mul_zero, add_zero]
    exact hhalf_lt
  · by_cases h2 : (1 : ℝ) ∈ ({c} : Set ℝ)
    · simp only [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, Pi.one_apply, mul_zero,
        mul_one, zero_add]
      exact hhalf_lt
    · simp only [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, mul_zero, add_zero]
      exact zero_lt_one

private lemma shiftedRademacher_isNondegenerate : IsNondegenerate shiftedRademacher := by
  intro c
  unfold shiftedRademacher
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton c),
    Measure.dirac_apply' _ (measurableSet_singleton c)]
  have hhalf_lt : ENNReal.ofReal (1 / 2 : ℝ) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
  by_cases h0 : (0 : ℝ) ∈ ({c} : Set ℝ)
  · have hne : (2 : ℝ) ∉ ({c} : Set ℝ) := by
      simp only [Set.mem_singleton_iff] at h0 ⊢; linarith
    simp only [Set.indicator_of_mem h0, Set.indicator_of_notMem hne, Pi.one_apply, mul_one,
      mul_zero, add_zero]
    exact hhalf_lt
  · by_cases h2 : (2 : ℝ) ∈ ({c} : Set ℝ)
    · simp only [Set.indicator_of_notMem h0, Set.indicator_of_mem h2, Pi.one_apply, mul_zero,
        mul_one, zero_add]
      exact hhalf_lt
    · simp only [Set.indicator_of_notMem h0, Set.indicator_of_notMem h2, mul_zero, add_zero]
      exact zero_lt_one

private lemma rademacher_hasFiniteSecondMoment : HasFiniteSecondMoment rademacher := by
  unfold HasFiniteSecondMoment rademacher
  have hne0 : ENNReal.ofReal (1 / 2 : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  rw [integrable_add_measure, integrable_smul_measure hne0 ENNReal.ofReal_ne_top,
    integrable_smul_measure hne0 ENNReal.ofReal_ne_top]
  exact ⟨integrable_dirac (by simp), integrable_dirac (by simp)⟩

private lemma rademacher_hasZeroMean : HasZeroMean rademacher := by
  have hne0 : ENNReal.ofReal (1 / 2 : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hint1 : Integrable (fun x : ℝ => x) (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (-1 : ℝ)) :=
    (integrable_smul_measure hne0 ENNReal.ofReal_ne_top).mpr (integrable_dirac (by simp))
  have hint2 : Integrable (fun x : ℝ => x) (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (1 : ℝ)) :=
    (integrable_smul_measure hne0 ENNReal.ofReal_ne_top).mpr (integrable_dirac (by simp))
  refine ⟨integrable_add_measure.mpr ⟨hint1, hint2⟩, ?_⟩
  unfold rademacher
  rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

private lemma shiftedRademacher_not_hasZeroMean : ¬ HasZeroMean shiftedRademacher := by
  intro ⟨_, hzero⟩
  have hne0 : ENNReal.ofReal (1 / 2 : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hint1 : Integrable (fun x : ℝ => x) (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (0 : ℝ)) :=
    (integrable_smul_measure hne0 ENNReal.ofReal_ne_top).mpr (integrable_dirac (by simp))
  have hint2 : Integrable (fun x : ℝ => x) (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (2 : ℝ)) :=
    (integrable_smul_measure hne0 ENNReal.ofReal_ne_top).mpr (integrable_dirac (by simp))
  unfold shiftedRademacher at hzero
  rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by norm_num)] at hzero
  norm_num at hzero

/-! ### Hypothesis-Satisfiability Witnesses (6 of 7 Compared Theorems; 1 Has 0 Binders) -/

theorem smallBall_secondMoment_bound_nonvacuous :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (_ : IsNondegenerate μ)
      (_ : HasFiniteSecondMoment μ) (_ : HasZeroMean μ), True :=
  ⟨rademacher, rademacher_isProb, rademacher_isNondegenerate,
    rademacher_hasFiniteSecondMoment, rademacher_hasZeroMean, trivial⟩

theorem relAntiConc_of_zeroMean_finiteSecondMoment_nonvacuous :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (_ : IsNondegenerate μ)
      (_ : HasFiniteSecondMoment μ) (_ : HasZeroMean μ), True :=
  ⟨rademacher, rademacher_isProb, rademacher_isNondegenerate,
    rademacher_hasFiniteSecondMoment, rademacher_hasZeroMean, trivial⟩

theorem relAntiConc_sqrtScale_absorbs_exp_nonvacuous :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (_ : IsNondegenerate μ)
      (_ : HasFiniteSecondMoment μ) (_ : HasZeroMean μ) (K : ℝ) (_ : 1 / 2 ≤ K), True :=
  ⟨rademacher, rademacher_isProb, rademacher_isNondegenerate,
    rademacher_hasFiniteSecondMoment, rademacher_hasZeroMean, 1, by norm_num, trivial⟩

theorem relAntiConc_sqrtScale_obstruction_nonvacuous :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (_ : IsNondegenerate μ)
      (_ : ¬ (HasFiniteSecondMoment μ ∧ HasZeroMean μ))
      (K C c : ℝ) (_ : 0 < K) (_ : 0 < C) (_ : 0 < c), True :=
  ⟨shiftedRademacher, shiftedRademacher_isProb, shiftedRademacher_isNondegenerate,
    fun h => shiftedRademacher_not_hasZeroMean h.2, 1, 1, 1, one_pos, one_pos, one_pos, trivial⟩

theorem relAntiConc_iff_zeroMean_finiteSecondMoment_nonvacuous :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (_ : IsNondegenerate μ), True :=
  ⟨rademacher, rademacher_isProb, rademacher_isNondegenerate, trivial⟩

-- Note: `symmetricPowerLaw_refutes_conjecture` has 0 binders (`witness_coverage = "inapplicable"`).

theorem relAntiConc_iIndepFun_eq_pi_nonvacuous :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ℙ : Measure Ω) (_ : IsProbabilityMeasure ℙ)
      (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (n : ℕ)
      (X : Fin n → Ω → ℝ) (_ : ∀ i, AEMeasurable (X i) ℙ)
      (_ : iIndepFun X ℙ) (_ : ∀ i, ℙ.map (X i) = μ)
      (a b : Fin n → ℝ), True := by
  have : IsProbabilityMeasure rademacher := rademacher_isProb
  refine ⟨Fin 1 → ℝ, inferInstance, Measure.pi (fun _ : Fin 1 => rademacher), inferInstance,
    rademacher, rademacher_isProb, 1, fun i ω => ω i,
    fun i => (measurable_pi_apply i).aemeasurable,
    iIndepFun_pi (fun _ => aemeasurable_id),
    fun i => (measurePreserving_eval (μ := fun _ : Fin 1 => rademacher) i).map_eq,
    ![1], ![0], trivial⟩

/-! ### Affirmative and Negative Specification Tests (All 9 Definitions) -/

-- 1-2. `dotProd`
theorem sanity_pos_dotProd_concrete :
    dotProd ![3, 4] ![1, -2] = -5 := by
  unfold dotProd
  simp [Fin.sum_univ_two]
  norm_num

theorem sanity_neg_dotProd_ne :
    dotProd ![1, 2] ![3, 4] ≠ 10 := by
  unfold dotProd
  simp [Fin.sum_univ_two]
  norm_num

-- 3-4. `euclidNormSq`
theorem sanity_pos_euclidNormSq_unit :
    euclidNormSq ![3 / 5, 4 / 5] = 1 := by
  unfold euclidNormSq
  simp [Fin.sum_univ_two]
  norm_num

theorem sanity_neg_euclidNormSq_not_unit :
    euclidNormSq ![1, 1] ≠ 1 := by
  unfold euclidNormSq
  simp [Fin.sum_univ_two]

-- 5-7. `HasSmallLatticeDist`
theorem sanity_pos_HasSmallLatticeDist_e1 :
    HasSmallLatticeDist ![1] 1 1 := by
  refine ⟨one_pos, ![1], ?_, ?_⟩ <;> simp [euclidNormSq]

theorem sanity_neg_HasSmallLatticeDist_small_t :
    ¬ HasSmallLatticeDist ![1] 1 (1 / 4) := by
  rintro ⟨_, z, _, h100⟩
  simp only [euclidNormSq, Fin.sum_univ_one, Matrix.cons_val_zero, mul_one] at h100
  by_cases hz : z 0 ≤ 0
  · have hzR : (z 0 : ℝ) ≤ 0 := by exact_mod_cast hz
    nlinarith
  · have hzR : (1 : ℝ) ≤ (z 0 : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ z 0 by omega)
    nlinarith

theorem sanity_neg_HasSmallLatticeDist_nonpos :
    ¬ HasSmallLatticeDist ![1] 1 0 := by
  rintro ⟨ht, _⟩
  exact lt_irrefl 0 ht

-- 8-10. `essentialLCD`
theorem sanity_pos_essentialLCD_e1_le_one :
    essentialLCD 1 ![1] ≤ 1 := by
  rw [← ENNReal.ofReal_one]
  exact sInf_le ⟨1, sanity_pos_HasSmallLatticeDist_e1, rfl⟩

theorem sanity_pos_essentialLCD_e1_ge_half :
    ENNReal.ofReal (1 / 2 : ℝ) ≤ essentialLCD 1 ![1] := by
  unfold essentialLCD
  refine le_sInf ?_
  rintro r ⟨t, ⟨ht_pos, z, _, h100⟩, rfl⟩
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [euclidNormSq, Fin.sum_univ_one, Matrix.cons_val_zero, mul_one] at h100
  by_contra hlt
  push Not at hlt
  by_cases hz : z 0 ≤ 0
  · have hzR : (z 0 : ℝ) ≤ 0 := by exact_mod_cast hz
    nlinarith
  · have hzR : (1 : ℝ) ≤ (z 0 : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ z 0 by omega)
    nlinarith

theorem sanity_neg_essentialLCD_e1_ne_zero :
    essentialLCD 1 ![1] ≠ 0 := by
  intro h0
  have hge := sanity_pos_essentialLCD_e1_ge_half
  rw [h0] at hge
  exact not_lt_of_ge hge (ENNReal.ofReal_pos.mpr (by norm_num))

-- 11-12. `IsNondegenerate`
theorem sanity_pos_IsNondegenerate_rademacher :
    IsNondegenerate rademacher :=
  rademacher_isNondegenerate

theorem sanity_neg_IsNondegenerate_dirac :
    ¬ IsNondegenerate (Measure.dirac (0 : ℝ)) := by
  intro hnd
  have h := hnd 0
  simp [Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ))] at h

-- 13-14. `HasFiniteSecondMoment`
theorem sanity_pos_HasFiniteSecondMoment_rademacher :
    HasFiniteSecondMoment rademacher :=
  rademacher_hasFiniteSecondMoment

theorem sanity_neg_HasFiniteSecondMoment_volume :
    ¬ HasFiniteSecondMoment (volume : Measure ℝ) := by
  intro h2
  have hfin := h2.2
  unfold HasFiniteIntegral at hfin
  have htop : (⊤ : ℝ≥0∞) ≤ ∫⁻ x : ℝ, ‖x ^ 2‖ₑ ∂volume := by
    calc (⊤ : ℝ≥0∞) = 1 * volume (Ici (1 : ℝ)) := by rw [Real.volume_Ici, one_mul]
      _ = ∫⁻ _ in Ici (1 : ℝ), (1 : ℝ≥0∞) ∂volume := by rw [setLIntegral_const]
      _ ≤ ∫⁻ x in Ici (1 : ℝ), ‖x ^ 2‖ₑ ∂volume := by
          refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ici).mono fun x hx => ?_)
          have hx1 : (1 : ℝ) ≤ x := hx
          have hsq : (1 : ℝ) ≤ x ^ 2 := by nlinarith
          rw [Real.enorm_eq_ofReal (sq_nonneg x), ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal hsq
      _ ≤ ∫⁻ x : ℝ, ‖x ^ 2‖ₑ ∂volume :=
          (lintegral_mono_set (subset_univ _)).trans_eq (by rw [Measure.restrict_univ])
  exact not_lt_of_ge htop hfin

-- 15-16. `HasZeroMean`
theorem sanity_pos_HasZeroMean_rademacher :
    HasZeroMean rademacher :=
  rademacher_hasZeroMean

theorem sanity_neg_HasZeroMean_shifted :
    ¬ HasZeroMean shiftedRademacher :=
  shiftedRademacher_not_hasZeroMean

-- 17-18. `SatisfiesRelAntiConc`
theorem sanity_pos_SatisfiesRelAntiConc_zero_measure :
    SatisfiesRelAntiConc (0 : Measure ℝ) 1 1 := by
  refine ⟨one_pos, one_pos, fun n hn a b _ γ _ => ?_⟩
  have huniv : Measure.pi (fun _ : Fin n => (0 : Measure ℝ)) univ = 0 := by
    rw [Measure.pi_univ]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) (by simp)
  have hzero : Measure.pi (fun _ : Fin n => (0 : Measure ℝ))
      { x : Fin n → ℝ | |dotProd a x| ≤ |dotProd b x| } = 0 :=
    le_antisymm ((measure_mono (subset_univ _)).trans_eq huniv) bot_le
  rw [hzero]
  exact bot_le

theorem sanity_neg_SatisfiesRelAntiConc_nonpos_C :
    ¬ SatisfiesRelAntiConc rademacher 0 1 := by
  rintro ⟨hC, _⟩
  exact lt_irrefl 0 hC

-- 19-20. `symmetricPowerLaw`
theorem sanity_pos_symmetricPowerLaw_singleton_zero :
    symmetricPowerLaw {0} = 0 := by
  rw [symmetricPowerLaw, withDensity_apply _ (measurableSet_singleton (0 : ℝ)),
    Measure.restrict_eq_zero.mpr Real.volume_singleton, lintegral_zero_measure]

theorem sanity_neg_symmetricPowerLaw_Icc_ne_zero :
    symmetricPowerLaw (Icc (1 : ℝ) 2) ≠ 0 := by
  rw [symmetricPowerLaw, withDensity_apply _ measurableSet_Icc]
  set c : ℝ := (3 / 4 : ℝ) * (2 : ℝ) ^ (-(5 / 2 : ℝ))
  have hc_pos : 0 < c := mul_pos (by norm_num) (Real.rpow_pos_of_pos two_pos _)
  have hge : ENNReal.ofReal c ≤
      ∫⁻ x in Icc (1 : ℝ) 2,
        (if 1 ≤ |x| then ENNReal.ofReal ((3 / 4 : ℝ) * |x| ^ (-(5 / 2 : ℝ))) else 0) ∂volume := by
    calc ENNReal.ofReal c
        = ENNReal.ofReal c * volume (Icc (1 : ℝ) 2) := by
            rw [Real.volume_Icc]; norm_num
      _ = ∫⁻ _ in Icc (1 : ℝ) 2, ENNReal.ofReal c ∂volume := by rw [setLIntegral_const]
      _ ≤ ∫⁻ x in Icc (1 : ℝ) 2,
            (if 1 ≤ |x| then ENNReal.ofReal ((3 / 4 : ℝ) * |x| ^ (-(5 / 2 : ℝ))) else 0) ∂volume := by
          refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono fun x hx => ?_)
          have hx_pos : 0 < x := zero_lt_one.trans_le hx.1
          have habs : |x| = x := abs_of_pos hx_pos
          have h1 : (1 : ℝ) ≤ |x| := by rw [habs]; exact hx.1
          rw [if_pos h1, habs]
          refine ENNReal.ofReal_le_ofReal ?_
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hx_pos hx.2 (by norm_num)) (by norm_num)
  intro h0
  rw [h0] at hge
  exact not_lt_of_ge hge (ENNReal.ofReal_pos.mpr hc_pos)

end KrishnapurSarkarAnticoncentration.Sanity
