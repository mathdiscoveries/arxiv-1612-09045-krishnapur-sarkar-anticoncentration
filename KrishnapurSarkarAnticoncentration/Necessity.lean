/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KrishnapurSarkarAnticoncentration.Defs
public import KrishnapurSarkarAnticoncentration.Sufficiency
import KrishnapurSarkarAnticoncentration.BasicBounds
import KrishnapurSarkarAnticoncentration.FourierBound
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Necessity, Obstruction to Unrestricted Conjecture (1), and Symmetric Heavy-Tailed Counterexample

Proves:
- Equation (E): if `¬ (HasFiniteSecondMoment μ ∧ HasZeroMean μ)`, then for every fixed `R > 0`,
  `ℙ(|X₁ + ⋯ + X_N| ≤ R √N) → 0` as `N → ∞` (via Fejér/sinc² + dominated convergence when
  `E[X²] = ∞`, and via Chebyshev when `E[X²] < ∞` and `E[X] ≠ 0`).
- `relAntiConc_sqrtScale_obstruction`: disjoint flat blocks refute both (A) and Equation (1)
  at every fixed scale `γ = K √n` (`K > 0`).
- `relAntiConc_iff_zeroMean_finiteSecondMoment`: headline exact moment characterization.
- `symmetricPowerLaw_refutes_conjecture`: explicit centered symmetric integrable counterexample
  `(3/4) |x|^{-5/2} 1_{|x| ≥ 1}`.
-/

@[expose] public section

open scoped Real ENNReal MeasureTheory Topology
open MeasureTheory ProbabilityTheory Set Filter

namespace KrishnapurSarkarAnticoncentration

/-! ### Part 1: Equation (E) — Small-Ball Decay of Normalized Sums -/

private lemma abs_sub_round_eq_abs_of_le_half {y : ℝ} (hy : |y| ≤ 1 / 2) :
    |y - (round y : ℝ)| = |y| := by
  rw [abs_le] at hy
  by_cases hlt : y < 1 / 2
  · have h0 : round y = 0 := round_eq_zero_iff.mpr ⟨hy.1, hlt⟩
    rw [h0]; simp
  · have heq : y = 1 / 2 := le_antisymm hy.2 (not_lt.mp hlt)
    rw [heq]
    have h1 : round (1 / 2 : ℝ) = 1 := by
      simpa [one_div] using (round_two_inv (α := ℝ))
    rw [h1]; norm_num

/-- Infinite second moment forces `∫⁻ (p.1 - p.2)² ∂(μ.prod μ) = ⊤`. -/
private lemma lintegral_sq_diff_eq_top_of_not_secondMoment (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hnot2 : ¬ HasFiniteSecondMoment μ) :
    ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((p.1 - p.2) ^ 2) ∂(μ.prod μ) = ⊤ := by
  have htop_x : ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂μ = ⊤ := by
    by_contra hne
    apply hnot2
    refine ⟨(continuous_pow 2).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have hrew : (fun x : ℝ => ‖x ^ 2‖ₑ) = fun x => ENNReal.ofReal (x ^ 2) := by
      funext x
      rw [Real.enorm_eq_ofReal (sq_nonneg x)]
    rw [hrew]
    exact lt_top_iff_ne_top.mpr hne
  -- Pick `M : ℕ` with `μ (Icc (-M) M) > 0`
  have hex_M : ∃ M : ℕ, 0 < μ (Icc (-(M : ℝ)) (M : ℝ)) := by
    by_contra hno
    push Not at hno
    have hcov : (⋃ M : ℕ, Icc (-(M : ℝ)) (M : ℝ)) = univ := by
      ext y
      simp only [mem_iUnion, mem_Icc, mem_univ, iff_true]
      obtain ⟨M, hM⟩ := exists_nat_gt |y|
      rw [abs_lt] at hM
      exact ⟨M, hM.1.le, hM.2.le⟩
    have h0 : μ (⋃ M : ℕ, Icc (-(M : ℝ)) (M : ℝ)) = 0 := by
      refine le_antisymm ?_ bot_le
      calc μ (⋃ M : ℕ, Icc (-(M : ℝ)) (M : ℝ))
          ≤ ∑' M : ℕ, μ (Icc (-(M : ℝ)) (M : ℝ)) := measure_iUnion_le _
        _ = ∑' _ : ℕ, (0 : ℝ≥0∞) := by
            congr 1; funext M; exact le_antisymm (hno M) bot_le
        _ = 0 := by simp
    rw [hcov, measure_univ] at h0
    exact one_ne_zero h0
  obtain ⟨M, hM_pos⟩ := hex_M
  -- For every `y ∈ Icc (-M) M`, `∫⁻ x, ENNReal.ofReal ((x - y)²) ∂μ = ⊤`
  have hfiber_top : ∀ y ∈ Icc (-(M : ℝ)) (M : ℝ),
      ∫⁻ x : ℝ, ENNReal.ofReal ((x - y) ^ 2) ∂μ = ⊤ := by
    intro y hy
    by_contra hfin
    have hle : ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂μ ≤
        ENNReal.ofReal 2 * (∫⁻ x : ℝ, ENNReal.ofReal ((x - y) ^ 2) ∂μ) +
          ENNReal.ofReal (2 * (M : ℝ) ^ 2) := by
      calc ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂μ
          ≤ ∫⁻ x : ℝ, (ENNReal.ofReal 2 * ENNReal.ofReal ((x - y) ^ 2) +
              ENNReal.ofReal (2 * (M : ℝ) ^ 2)) ∂μ := by
            refine lintegral_mono fun x => ?_
            rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hy2 : y ^ 2 ≤ (M : ℝ) ^ 2 := by
              rw [← sq_abs y]
              have habs : |y| ≤ (M : ℝ) := abs_le.mpr hy
              nlinarith [abs_nonneg y]
            nlinarith [sq_nonneg ((x - y) - y)]
        _ = ENNReal.ofReal 2 * (∫⁻ x : ℝ, ENNReal.ofReal ((x - y) ^ 2) ∂μ) +
              ENNReal.ofReal (2 * (M : ℝ) ^ 2) := by
            rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_const, measure_univ, mul_one]
    rw [htop_x] at hle
    have hne_rhs :
        ENNReal.ofReal 2 * (∫⁻ x : ℝ, ENNReal.ofReal ((x - y) ^ 2) ∂μ) +
          ENNReal.ofReal (2 * (M : ℝ) ^ 2) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin, ENNReal.ofReal_ne_top⟩
    exact hne_rhs (top_unique hle)
  have hmeas_sq : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal ((p.1 - p.2) ^ 2)) (μ.prod μ) :=
    (ENNReal.continuous_ofReal.measurable.comp ((measurable_fst.sub measurable_snd).pow_const 2)).aemeasurable
  rw [lintegral_prod_symm _ hmeas_sq]
  have hge :
      ∫⁻ y in Icc (-(M : ℝ)) (M : ℝ), (⊤ : ℝ≥0∞) ∂μ ≤
        ∫⁻ y : ℝ, ∫⁻ x : ℝ, ENNReal.ofReal ((x - y) ^ 2) ∂μ ∂μ := by
    calc ∫⁻ y in Icc (-(M : ℝ)) (M : ℝ), (⊤ : ℝ≥0∞) ∂μ
        = ∫⁻ y in Icc (-(M : ℝ)) (M : ℝ),
            (∫⁻ x : ℝ, ENNReal.ofReal ((x - y) ^ 2) ∂μ) ∂μ := by
          refine setLIntegral_congr_fun measurableSet_Icc fun y hy => (hfiber_top y hy).symm
      _ ≤ ∫⁻ y : ℝ, ∫⁻ x : ℝ, ENNReal.ofReal ((x - y) ^ 2) ∂μ ∂μ :=
          setLIntegral_le_lintegral _ _
  rw [setLIntegral_const, ENNReal.top_mul hM_pos.ne'] at hge
  exact top_unique hge

/-- Under infinite second moment, `(1 - ‖φ(t)‖²) / t² → ∞` as `t → 0`, so
`‖φ(w / √N)‖ ^ N → 0` for every fixed `w ≠ 0`. -/
private lemma norm_charFun_pow_tendsto_zero_of_not_secondMoment (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hnot2 : ¬ HasFiniteSecondMoment μ) {w : ℝ} (hw : w ≠ 0) :
    Tendsto (fun N : ℕ => ‖charFunReal μ (w / Real.sqrt (N : ℝ))‖ ^ N) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Pick `K_big > 0` so `exp (-4 * w² * K_big) < ε`
  have hw2 : 0 < w ^ 2 := sq_pos_of_ne_zero hw
  obtain ⟨K_nat, hK_nat⟩ := exists_nat_gt ((max 1 (1 / ε)) / (4 * w ^ 2))
  set K_big : ℝ := (K_nat : ℝ) + 1
  have hK_pos : 0 < K_big := by positivity
  have hexp_lt : Real.exp (-4 * w ^ 2 * K_big) < ε := by
    have h1 : 4 * w ^ 2 * K_big ≤ Real.exp (4 * w ^ 2 * K_big) := by
      have := Real.add_one_le_exp (4 * w ^ 2 * K_big); linarith
    have hinv : Real.exp (-4 * w ^ 2 * K_big) ≤ (4 * w ^ 2 * K_big)⁻¹ := by
      rw [show -4 * w ^ 2 * K_big = -(4 * w ^ 2 * K_big) by ring, Real.exp_neg]
      exact inv_anti₀ (by positivity) h1
    have hgt : 1 / ε < 4 * w ^ 2 * K_big := by
      have h2 : max 1 (1 / ε) < 4 * w ^ 2 * (K_nat : ℝ) := by
        have := (div_lt_iff₀ (by positivity : 0 < 4 * w ^ 2)).mp hK_nat
        linarith
      have h3 : 1 / ε ≤ max 1 (1 / ε) := le_max_right _ _
      nlinarith
    have hinv_lt : (4 * w ^ 2 * K_big)⁻¹ < ε := by
      rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
      have := (div_lt_iff₀ hε).mp hgt
      linarith
    exact hinv.trans_lt hinv_lt
  -- Monotone convergence: pick `M : ℕ` with `∫_{|p.1 - p.2| ≤ M} (p.1 - p.2)² ∂(μ × μ) ≥ K_big`
  let g : ℕ → ℝ × ℝ → ℝ≥0∞ := fun M p =>
    if |p.1 - p.2| ≤ (M : ℝ) then ENNReal.ofReal ((p.1 - p.2) ^ 2) else 0
  have hg_mono : Monotone g := by
    intro M₁ M₂ hM p
    dsimp [g]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; exact h2 (h1.trans (Nat.cast_le.mpr hM))
    · exact bot_le
    · exact le_rfl
  have hg_meas : ∀ M, Measurable (g M) := by
    intro M
    have hcont : Continuous (fun p : ℝ × ℝ => |p.1 - p.2|) :=
      continuous_abs.comp (continuous_fst.sub continuous_snd)
    exact Measurable.ite (measurableSet_le hcont.measurable measurable_const)
      (ENNReal.continuous_ofReal.measurable.comp ((measurable_fst.sub measurable_snd).pow_const 2))
      measurable_const
  have hsup_eq : (⨆ M : ℕ, ∫⁻ p, g M p ∂(μ.prod μ)) = ⊤ := by
    rw [← lintegral_iSup hg_meas hg_mono]
    have hpt : (fun p : ℝ × ℝ => ⨆ M : ℕ, g M p) = fun p => ENNReal.ofReal ((p.1 - p.2) ^ 2) := by
      funext p
      apply le_antisymm
      · refine iSup_le fun M => ?_
        dsimp [g]; split_ifs <;> [exact le_rfl; exact bot_le]
      · obtain ⟨M, hM⟩ := exists_nat_gt |p.1 - p.2|
        refine le_iSup_of_le M ?_
        simp [g, hM.le]
    rw [hpt]
    exact lintegral_sq_diff_eq_top_of_not_secondMoment μ hnot2
  have hex_M : ∃ M : ℕ, ENNReal.ofReal K_big < ∫⁻ p, g M p ∂(μ.prod μ) := by
    by_contra hno
    push Not at hno
    have hle : (⨆ M : ℕ, ∫⁻ p, g M p ∂(μ.prod μ)) ≤ ENNReal.ofReal K_big := iSup_le hno
    rw [hsup_eq] at hle
    exact ENNReal.ofReal_ne_top (top_unique hle)
  obtain ⟨M, hM_gt⟩ := hex_M
  -- Choose `N₀` so for all `N ≥ N₀`, `|w| / √N ≤ 1 / (2 * (M + 1))`
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((2 * ((M : ℝ) + 1) * |w|) ^ 2)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N₀ 1).trans hN)
  have hN_real : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hsqN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_real
  set t : ℝ := w / Real.sqrt (N : ℝ)
  have ht_le : |t| * (M : ℝ) ≤ 1 / 2 := by
    have hN_gt : (2 * ((M : ℝ) + 1) * |w|) ^ 2 < (N : ℝ) :=
      hN₀.trans_le (by exact_mod_cast (le_max_left N₀ 1).trans hN)
    have hsq_gt : 2 * ((M : ℝ) + 1) * |w| < Real.sqrt (N : ℝ) := by
      have h1 : Real.sqrt ((2 * ((M : ℝ) + 1) * |w|) ^ 2) < Real.sqrt (N : ℝ) :=
        Real.sqrt_lt_sqrt (sq_nonneg _) hN_gt
      rwa [Real.sqrt_sq (by positivity)] at h1
    rw [abs_div, abs_of_pos hsqN_pos, div_mul_eq_mul_div, div_le_iff₀ hsqN_pos]
    nlinarith [abs_nonneg w]
  -- Lower-bound `1 - ‖φ(t)‖² ≥ 8 * t² * K_big`
  have hu_ge : 8 * t ^ 2 * K_big ≤ 1 - ‖charFunReal μ t‖ ^ 2 := by
    rw [one_sub_norm_sq_charFun_eq_prod_cos μ t]
    have hmeas_E : MeasurableSet { p : ℝ × ℝ | |p.1 - p.2| ≤ (M : ℝ) } :=
      measurableSet_le (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable measurable_const
    have hint_cos : Integrable (fun p : ℝ × ℝ => 1 - Real.cos (2 * Real.pi * t * (p.1 - p.2))) (μ.prod μ) := by
      refine Integrable.of_bound
        (continuous_const.sub (Real.continuous_cos.comp
          (continuous_const.mul (continuous_fst.sub continuous_snd)))).aestronglyMeasurable
        2 (Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs]
      have h := Real.abs_cos_le_one (2 * Real.pi * t * (p.1 - p.2))
      rw [abs_le] at h ⊢; constructor <;> linarith
    have hint_g : Integrable (fun p : ℝ × ℝ => if |p.1 - p.2| ≤ (M : ℝ) then (p.1 - p.2) ^ 2 else 0)
        (μ.prod μ) := by
      refine Integrable.of_bound
        ((Measurable.ite hmeas_E ((measurable_fst.sub measurable_snd).pow_const 2)
          measurable_const).aestronglyMeasurable)
        ((M : ℝ) ^ 2) (Eventually.of_forall fun p => ?_)
      split_ifs with hp
      · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        nlinarith [abs_nonneg (p.1 - p.2)]
      · simp [sq_nonneg]
    have hK_le_int : K_big ≤ ∫ p : ℝ × ℝ, (if |p.1 - p.2| ≤ (M : ℝ) then (p.1 - p.2) ^ 2 else 0) ∂(μ.prod μ) := by
      have hof := ofReal_integral_eq_lintegral_ofReal hint_g (Eventually.of_forall fun p => by
        dsimp only; split_ifs <;> [exact sq_nonneg _; exact le_rfl])
      have hg_eq : (fun p : ℝ × ℝ => ENNReal.ofReal (if |p.1 - p.2| ≤ (M : ℝ) then (p.1 - p.2) ^ 2 else 0)) = g M := by
        funext p; dsimp [g]; split_ifs <;> simp
      rw [hg_eq] at hof
      have hle_ofReal : ENNReal.ofReal K_big ≤
          ENNReal.ofReal (∫ p, (if |p.1 - p.2| ≤ (M : ℝ) then (p.1 - p.2) ^ 2 else 0) ∂(μ.prod μ)) := by
        rw [hof]; exact hM_gt.le
      exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun p => by split_ifs <;> [exact sq_nonneg _; exact le_rfl])).mp hle_ofReal
    have hpt : ∀ p : ℝ × ℝ,
        8 * t ^ 2 * (if |p.1 - p.2| ≤ (M : ℝ) then (p.1 - p.2) ^ 2 else 0) ≤
          1 - Real.cos (2 * Real.pi * t * (p.1 - p.2)) := by
      intro p
      split_ifs with hp
      · have hle_half : |t * (p.1 - p.2)| ≤ 1 / 2 := by
          rw [abs_mul]; nlinarith [abs_nonneg t]
        have hcos := one_sub_cos_two_pi_ge (t * (p.1 - p.2))
        rw [← sq_abs (t * (p.1 - p.2) - _), abs_sub_round_eq_abs_of_le_half hle_half, sq_abs] at hcos
        have hrew1 : 2 * Real.pi * (t * (p.1 - p.2)) = 2 * Real.pi * t * (p.1 - p.2) := by ring
        have hrew2 : 8 * (t * (p.1 - p.2)) ^ 2 = 8 * t ^ 2 * (p.1 - p.2) ^ 2 := by ring
        rw [hrew1] at hcos
        linarith
      · rw [mul_zero]; linarith [Real.cos_le_one (2 * Real.pi * t * (p.1 - p.2))]
    have hmono := integral_mono (hint_g.const_mul (8 * t ^ 2)) hint_cos hpt
    rw [integral_const_mul] at hmono
    exact (mul_le_mul_of_nonneg_left hK_le_int (by positivity)).trans hmono
  -- Finish: `‖φ(t)‖^N ≤ exp(-N * (1 - ‖φ(t)‖²) / 2) ≤ exp(-4 * w² * K_big) < ε`
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (norm_nonneg _) N)]
  have h1 : ‖charFunReal μ t‖ ^ N ≤ Real.exp (-(N : ℝ) * (1 - ‖charFunReal μ t‖ ^ 2) / 2) := by
    calc ‖charFunReal μ t‖ ^ N
        ≤ (Real.exp (-(1 - ‖charFunReal μ t‖ ^ 2) / 2)) ^ N :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_charFunReal_le_exp μ t) N
      _ = Real.exp ((N : ℝ) * (-(1 - ‖charFunReal μ t‖ ^ 2) / 2)) := (Real.exp_nat_mul _ N).symm
      _ = Real.exp (-(N : ℝ) * (1 - ‖charFunReal μ t‖ ^ 2) / 2) := by congr 1; ring
  have h2 : Real.exp (-(N : ℝ) * (1 - ‖charFunReal μ t‖ ^ 2) / 2) ≤
      Real.exp (-4 * w ^ 2 * K_big) := by
    refine Real.exp_le_exp.mpr ?_
    have hNt2 : (N : ℝ) * t ^ 2 = w ^ 2 := by
      dsimp [t]; rw [div_pow, Real.sq_sqrt hN_real.le]; field_simp [hN_real.ne']
    have hmul := mul_le_mul_of_nonneg_left hu_ge hN_real.le
    nlinarith
  exact (h1.trans h2).trans_lt hexp_lt

/-- Equation (E): whenever `μ` fails `HasFiniteSecondMoment μ ∧ HasZeroMean μ`,
for every fixed `R > 0`, `ℙ(|X₁ + ⋯ + X_N| ≤ R √N) → 0` as `N → ∞`. -/
private lemma smallBall_flatSum_tendsto_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hfail : ¬ (HasFiniteSecondMoment μ ∧ HasZeroMean μ)) {R : ℝ} (hR : 0 < R) :
    ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      Measure.pi (fun _ : Fin N => μ)
        { x : Fin N → ℝ | |∑ i : Fin N, x i| ≤ R * Real.sqrt (N : ℝ) } ≤ ENNReal.ofReal δ := by
  intro δ hδ
  by_cases h2 : HasFiniteSecondMoment μ
  · -- Case `E[X²] < ∞` and `E[X] ≠ 0`: direct Chebyshev inequality
    have h1_int : Integrable (fun x : ℝ => x) μ := by
      refine Integrable.mono' ((integrable_const (1 : ℝ)).add h2)
        continuous_id.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs]
      change |x| ≤ 1 + x ^ 2
      nlinarith [sq_nonneg (|x| - 1), sq_abs x]
    set m₀ : ℝ := ∫ x : ℝ, x ∂μ
    have hm₀_ne : m₀ ≠ 0 := fun hm0 => hfail ⟨h2, ⟨h1_int, hm0⟩⟩
    have hm₀_pos : 0 < |m₀| := abs_pos.mpr hm₀_ne
    set σsq : ℝ := ∫ x : ℝ, x ^ 2 ∂μ
    have hσ0 : 0 ≤ σsq := integral_nonneg fun x => sq_nonneg x
    -- Pick `N₀ ≥ 1` with `√N ≥ 2 R / |m₀|` and `4 σsq / (N m₀²) ≤ δ` for all `N ≥ N₀`
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((2 * R / |m₀|) ^ 2)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (4 * σsq / (δ * m₀ ^ 2))
    set N₀ : ℕ := max (max N₁ N₂) 1
    refine ⟨N₀, le_max_right _ _, fun N hN => ?_⟩
    have hN_ge1 : 1 ≤ N := (le_max_right _ _).trans hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_ge1
    have hsq_ge : 2 * R ≤ |m₀| * Real.sqrt (N : ℝ) := by
      have h1 : (2 * R / |m₀|) ^ 2 < (N : ℝ) :=
        hN₁.trans_le (by exact_mod_cast ((le_max_left N₁ N₂).trans (le_max_left _ 1)).trans hN)
      have h2' : 2 * R / |m₀| < Real.sqrt (N : ℝ) := by
        have := Real.sqrt_lt_sqrt (sq_nonneg _) h1
        rwa [Real.sqrt_sq (by positivity)] at this
      have h3 := (div_lt_iff₀ hm₀_pos).mp h2'
      linarith
    set μN : Measure (Fin N → ℝ) := Measure.pi (fun _ : Fin N => μ)
    -- On `|∑ x_i| ≤ R √N`, we have `|∑ (x_i - m₀)| ≥ N |m₀| / 2`, so `(∑ (x_i - m₀))² ≥ N² m₀² / 4`
    have hsub : { x : Fin N → ℝ | |∑ i : Fin N, x i| ≤ R * Real.sqrt (N : ℝ) } ⊆
        { x : Fin N → ℝ | ((N : ℝ) * |m₀| / 2) ^ 2 ≤ (∑ i : Fin N, (x i - m₀)) ^ 2 } := by
      intro x hx
      show ((N : ℝ) * |m₀| / 2) ^ 2 ≤ (∑ i : Fin N, (x i - m₀)) ^ 2
      have hsum_eq : ∑ i : Fin N, (x i - m₀) = (∑ i : Fin N, x i) - (N : ℝ) * m₀ := by
        simp [Finset.sum_sub_distrib]
      rw [hsum_eq]
      have hNsq : R * Real.sqrt (N : ℝ) ≤ (N : ℝ) * |m₀| / 2 := by
        have hmul := mul_le_mul_of_nonneg_right hsq_ge (Real.sqrt_nonneg (N : ℝ))
        rw [mul_assoc |m₀|, Real.mul_self_sqrt hN_pos.le] at hmul
        linarith
      have hdiff_ge : (N : ℝ) * |m₀| / 2 ≤ |(∑ i : Fin N, x i) - (N : ℝ) * m₀| := by
        have htri : |(N : ℝ) * m₀| - |∑ i : Fin N, x i| ≤ |(∑ i : Fin N, x i) - (N : ℝ) * m₀| := by
          have := abs_sub_abs_le_abs_sub ((N : ℝ) * m₀) (∑ i : Fin N, x i)
          rw [abs_sub_comm] at this
          exact this
        rw [abs_mul, abs_of_pos hN_pos] at htri
        linarith [mem_setOf_eq.mp hx]
      rw [← sq_abs ((∑ i : Fin N, x i) - (N : ℝ) * m₀)]
      exact pow_le_pow_left₀ (by positivity) hdiff_ge 2
    -- Compute `∫ (∑ (x_i - m₀))² ∂μN ≤ N * σsq`
    have hvar_int : Integrable (fun x : Fin N → ℝ => (∑ i : Fin N, (x i - m₀)) ^ 2) μN := by
      have hexp : (fun x : Fin N → ℝ => (∑ i : Fin N, (x i - m₀)) ^ 2) =
          fun x => ∑ i : Fin N, ∑ j : Fin N, (x i - m₀) * (x j - m₀) := by
        funext x; rw [sq, Finset.sum_mul_sum]
      rw [hexp]
      refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
      have hprod : (fun x : Fin N → ℝ => (x i - m₀) * (x j - m₀)) =
          fun x => ∏ k : Fin N, (if k = i then x k - m₀ else 1) * (if k = j then x k - m₀ else 1) := by
        funext x
        rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
      rw [hprod]
      refine Integrable.fintype_prod
        (f := fun (k : Fin N) (y : ℝ) => (if k = i then y - m₀ else 1) * (if k = j then y - m₀ else 1)) fun k => ?_
      have hsub1 : Integrable (fun y : ℝ => y - m₀) μ := h1_int.sub (integrable_const m₀)
      have hsub2 : Integrable (fun y : ℝ => (y - m₀) ^ 2) μ := by
        have : (fun y : ℝ => (y - m₀) ^ 2) = fun y => y ^ 2 - 2 * m₀ * y + m₀ ^ 2 := by
          funext y; ring
        rw [this]
        exact (h2.sub (h1_int.const_mul (2 * m₀))).add (integrable_const _)
      by_cases hki : k = i
      · subst hki
        by_cases hkj : k = j
        · subst hkj; simp only [↓reduceIte, ← sq]; exact hsub2
        · simp only [↓reduceIte, hkj, mul_one]; exact hsub1
      · by_cases hkj : k = j
        · subst hkj; simp only [hki, ↓reduceIte, one_mul]; exact hsub1
        · simp only [hki, hkj, ↓reduceIte, mul_one]; exact integrable_const 1
    have hvar_le : ∫ x : Fin N → ℝ, (∑ i : Fin N, (x i - m₀)) ^ 2 ∂μN ≤ (N : ℝ) * σsq := by
      have hexp : (fun x : Fin N → ℝ => (∑ i : Fin N, (x i - m₀)) ^ 2) =
          fun x => ∑ i : Fin N, ∑ j : Fin N, (x i - m₀) * (x j - m₀) := by
        funext x; rw [sq, Finset.sum_mul_sum]
      have hterm_int : ∀ i j : Fin N,
          Integrable (fun x : Fin N → ℝ => (x i - m₀) * (x j - m₀)) μN := by
        intro i j
        have hprod : (fun x : Fin N → ℝ => (x i - m₀) * (x j - m₀)) =
            fun x => ∏ k : Fin N, (if k = i then x k - m₀ else 1) * (if k = j then x k - m₀ else 1) := by
          funext x
          rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]
        rw [hprod]
        refine Integrable.fintype_prod
          (f := fun (k : Fin N) (y : ℝ) => (if k = i then y - m₀ else 1) * (if k = j then y - m₀ else 1)) fun k => ?_
        have hsub1 : Integrable (fun y : ℝ => y - m₀) μ := h1_int.sub (integrable_const m₀)
        have hsub2 : Integrable (fun y : ℝ => (y - m₀) ^ 2) μ := by
          have : (fun y : ℝ => (y - m₀) ^ 2) = fun y => y ^ 2 - 2 * m₀ * y + m₀ ^ 2 := by
            funext y; ring
          rw [this]
          exact (h2.sub (h1_int.const_mul (2 * m₀))).add (integrable_const _)
        by_cases hki : k = i
        · subst hki
          by_cases hkj : k = j
          · subst hkj; simp only [↓reduceIte, ← sq]; exact hsub2
          · simp only [↓reduceIte, hkj, mul_one]; exact hsub1
        · by_cases hkj : k = j
          · subst hkj; simp only [hki, ↓reduceIte, one_mul]; exact hsub1
          · simp only [hki, hkj, ↓reduceIte, mul_one]; exact integrable_const 1
      have hterm_eval : ∀ i j : Fin N,
          ∫ x : Fin N → ℝ, (x i - m₀) * (x j - m₀) ∂μN =
            if i = j then σsq - m₀ ^ 2 else 0 := by
        intro i j
        have hprod : (fun x : Fin N → ℝ => (x i - m₀) * (x j - m₀)) =
            fun x => ∏ k : Fin N, (if k = i then x k - m₀ else 1) * (if k = j then x k - m₀ else 1) := by
          funext x
          rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]
        rw [hprod,
          integral_fintype_prod_eq_prod (E := fun _ => ℝ)
            (fun k y => (if k = i then y - m₀ else 1) * (if k = j then y - m₀ else 1))]
        have hzero_1 : ∫ y : ℝ, (y - m₀) ∂μ = 0 := by
          rw [integral_sub h1_int (integrable_const m₀), integral_const, probReal_univ,
            one_smul, sub_self]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte]
          rw [Finset.prod_eq_single i]
          · simp only [↓reduceIte, ← sq]
            have : (fun y : ℝ => (y - m₀) ^ 2) = fun y => y ^ 2 - 2 * m₀ * y + m₀ ^ 2 := by
              funext y; ring
            have hsub_y : Integrable (fun y : ℝ => y ^ 2 - 2 * m₀ * y) μ :=
              h2.sub (h1_int.const_mul (2 * m₀))
            rw [this, integral_add hsub_y (integrable_const _),
              integral_sub h2 (h1_int.const_mul (2 * m₀)), integral_const_mul, integral_const,
              probReal_univ, one_smul]
            dsimp [σsq, m₀]; ring
          · intro k _ hki; simp [hki]
          · intro hnot; exact absurd (Finset.mem_univ i) hnot
        · simp only [hij, ↓reduceIte]
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          simp only [↓reduceIte, hij, mul_one, hzero_1]
      rw [hexp, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hterm_int i j]
      have hsum_eq :
          ∑ i : Fin N, ∫ x : Fin N → ℝ, (∑ j : Fin N, (x i - m₀) * (x j - m₀)) ∂μN =
            (N : ℝ) * (σsq - m₀ ^ 2) := by
        have h1 : ∀ i : Fin N,
            ∫ x : Fin N → ℝ, (∑ j : Fin N, (x i - m₀) * (x j - m₀)) ∂μN = σsq - m₀ ^ 2 := by
          intro i
          rw [integral_finsetSum _ fun j _ => hterm_int i j]
          simp [hterm_eval]
        simp [h1]; ring
      rw [hsum_eq]
      nlinarith [sq_nonneg m₀]
    -- Markov inequality
    set thresh : ℝ := ((N : ℝ) * |m₀| / 2) ^ 2
    have hthresh_pos : 0 < thresh := by positivity
    have hmarkov :
        ENNReal.ofReal thresh * μN { x | thresh ≤ (∑ i : Fin N, (x i - m₀)) ^ 2 } ≤
          ENNReal.ofReal ((N : ℝ) * σsq) := by
      have hmeas_S : MeasurableSet { x : Fin N → ℝ | thresh ≤ (∑ i : Fin N, (x i - m₀)) ^ 2 } :=
        measurableSet_le measurable_const
          ((continuous_finsetSum Finset.univ fun i _ =>
            (continuous_apply i).sub continuous_const).pow 2).measurable
      calc ENNReal.ofReal thresh * μN { x | thresh ≤ (∑ i : Fin N, (x i - m₀)) ^ 2 }
          = ∫⁻ _ in { x | thresh ≤ (∑ i : Fin N, (x i - m₀)) ^ 2 }, ENNReal.ofReal thresh ∂μN := by
              rw [setLIntegral_const]
        _ ≤ ∫⁻ x in { x | thresh ≤ (∑ i : Fin N, (x i - m₀)) ^ 2 },
              ENNReal.ofReal ((∑ i : Fin N, (x i - m₀)) ^ 2) ∂μN := by
              refine lintegral_mono_ae
                ((ae_restrict_mem hmeas_S).mono fun x hx => ENNReal.ofReal_le_ofReal hx)
        _ ≤ ∫⁻ x, ENNReal.ofReal ((∑ i : Fin N, (x i - m₀)) ^ 2) ∂μN :=
              setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal (∫ x, (∑ i : Fin N, (x i - m₀)) ^ 2 ∂μN) :=
              (ofReal_integral_eq_lintegral_ofReal hvar_int (Eventually.of_forall fun _ => sq_nonneg _)).symm
        _ ≤ ENNReal.ofReal ((N : ℝ) * σsq) := ENNReal.ofReal_le_ofReal hvar_le
    have hmul_inv := mul_le_mul_right hmarkov (ENNReal.ofReal thresh⁻¹)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hthresh_pos.ne',
      ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (by positivity)] at hmul_inv
    refine (measure_mono hsub).trans (hmul_inv.trans (ENNReal.ofReal_le_ofReal ?_))
    have hN_gt2 : 4 * σsq / (δ * m₀ ^ 2) < (N : ℝ) :=
      hN₂.trans_le (by exact_mod_cast ((le_max_right N₁ N₂).trans (le_max_left _ 1)).trans hN)
    have hsimp : thresh⁻¹ * ((N : ℝ) * σsq) = 4 * σsq / ((N : ℝ) * m₀ ^ 2) := by
      dsimp [thresh]
      rw [div_pow, mul_pow, sq_abs]
      field_simp [hN_pos.ne', hm₀_ne]; ring
    rw [hsimp, div_le_iff₀ (by positivity)]
    have h1 := (div_lt_iff₀ (by positivity : 0 < δ * m₀ ^ 2)).mp hN_gt2
    linarith
  · -- Case `E[X²] = ∞`: Fejér/sinc² majorant + dominated convergence on `Ihalf × Ihalf`
    set Ihalf : Set ℝ := Ioc (-(1 / 2 : ℝ)) (1 / 2)
    have hvol_half : volume Ihalf = 1 := by simp only [Ihalf, Real.volume_Ioc]; norm_num
    haveI : IsFiniteMeasure (volume.restrict Ihalf) := ⟨by simp [hvol_half]⟩
    set ν2 : Measure (ℝ × ℝ) := (volume.restrict Ihalf).prod (volume.restrict Ihalf)
    have hdiag_zero : ν2 { p : ℝ × ℝ | p.1 = p.2 } = 0 := by
      have hmeas_d : MeasurableSet { p : ℝ × ℝ | p.1 = p.2 } :=
        measurableSet_eq_fun measurable_fst measurable_snd
      rw [Measure.prod_apply hmeas_d]
      have hsec : ∀ x : ℝ, (volume.restrict Ihalf) (Prod.mk x ⁻¹' { p : ℝ × ℝ | p.1 = p.2 }) = 0 := by
        intro x
        have : Prod.mk x ⁻¹' { p : ℝ × ℝ | p.1 = p.2 } = {x} := by ext y; simp [eq_comm]
        rw [this, Measure.restrict_apply (measurableSet_singleton x)]
        exact measure_mono_null inter_subset_left Real.volume_singleton
      simp [hsec]
    have htend :
        Tendsto (fun N : ℕ =>
            ∫ p : ℝ × ℝ, ‖charFunReal μ ((p.1 - p.2) / (2 * R * Real.sqrt (N : ℝ)))‖ ^ N ∂ν2)
          atTop (𝓝 0) := by
      have hzero_int : (0 : ℝ) = ∫ _ : ℝ × ℝ, (0 : ℝ) ∂ν2 := by simp
      rw [hzero_int]
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const 1) ?_ ?_
      · intro N
        have hcont_phi : Continuous (fun s : ℝ => charFunReal μ s) := by
          unfold charFunReal
          refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
          · intro s; exact (continuous_charE.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
          · intro s; exact Eventually.of_forall fun x => by simp [charE_norm]
          · exact Eventually.of_forall fun x =>
              continuous_charE.comp (continuous_id.mul continuous_const)
        exact ((hcont_phi.comp ((continuous_fst.sub continuous_snd).div_const _)).norm.pow N).aestronglyMeasurable
      · intro N
        exact Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) N)]
          exact pow_le_one₀ (norm_nonneg _) (norm_charFunReal_le_one μ _)
      · have hae_ne : ∀ᵐ p ∂ν2, p.1 ≠ p.2 := by
          rw [ae_iff]
          simpa only [not_not] using hdiag_zero
        refine hae_ne.mono fun p hp => ?_
        have hw : (p.1 - p.2) / (2 * R) ≠ 0 := div_ne_zero (sub_ne_zero.mpr hp) (by positivity)
        have hrew : (fun N : ℕ => ‖charFunReal μ ((p.1 - p.2) / (2 * R * Real.sqrt (N : ℝ)))‖ ^ N) =
            fun N : ℕ => ‖charFunReal μ (((p.1 - p.2) / (2 * R)) / Real.sqrt (N : ℝ))‖ ^ N := by
          funext N; rw [div_div]
        rw [hrew]
        exact norm_charFun_pow_tendsto_zero_of_not_secondMoment μ h2 hw
    have hδ' : 0 < 4 * δ / Real.pi ^ 2 := by positivity
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨N₁, hN₁⟩ := htend (4 * δ / Real.pi ^ 2) hδ'
    set N₀ : ℕ := max N₁ 1
    refine ⟨N₀, le_max_right _ _, fun N hN => ?_⟩
    have hN_ge1 : 1 ≤ N := (le_max_right _ _).trans hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_ge1
    have hsqN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
    set μN : Measure (Fin N → ℝ) := Measure.pi (fun _ : Fin N => μ)
    set H : ℝ := R * Real.sqrt (N : ℝ)
    have hH_pos : 0 < H := mul_pos hR hsqN_pos
    -- Majorize indicator by `(π²/4) * fejerK ((∑ x_i) / (2 H))`
    have hcont_K : Continuous (fun x : Fin N → ℝ => fejerK ((∑ i : Fin N, x i) / (2 * H))) := by
      unfold fejerK fejerF
      have hF : Continuous (fun x : Fin N → ℝ =>
          ∫ u in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), Real.cos (2 * Real.pi * u * ((∑ i : Fin N, x i) / (2 * H)))) := by
        refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
        show Continuous (fun p : (Fin N → ℝ) × ℝ =>
          Real.cos (2 * Real.pi * p.2 * ((∑ i : Fin N, p.1 i) / (2 * H))))
        exact Real.continuous_cos.comp
          ((continuous_const.mul continuous_snd).mul
            ((continuous_finsetSum Finset.univ fun i _ =>
              (continuous_apply i).comp continuous_fst).div_const _))
      exact hF.pow 2
    have hK_int : Integrable (fun x : Fin N → ℝ => fejerK ((∑ i : Fin N, x i) / (2 * H))) μN := by
      refine Integrable.of_bound hcont_K.aestronglyMeasurable 1 (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (fejerK_nonneg _)]
      exact fejerK_le_one _
    have hmaj :
        μN { x : Fin N → ℝ | |∑ i : Fin N, x i| ≤ H } ≤
          ENNReal.ofReal ((Real.pi ^ 2 / 4) * ∫ x, fejerK ((∑ i : Fin N, x i) / (2 * H)) ∂μN) := by
      rw [ENNReal.ofReal_mul (by positivity),
        ofReal_integral_eq_lintegral_ofReal hK_int (Eventually.of_forall fun _ => fejerK_nonneg _),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hmeas_S : MeasurableSet { x : Fin N → ℝ | |∑ i : Fin N, x i| ≤ H } :=
        measurableSet_le (continuous_abs.comp (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)).measurable measurable_const
      calc μN { x | |∑ i : Fin N, x i| ≤ H }
          = ∫⁻ x, { x | |∑ i : Fin N, x i| ≤ H }.indicator (fun _ => (1 : ℝ≥0∞)) x ∂μN := by
              rw [lintegral_indicator hmeas_S, setLIntegral_const, one_mul]
        _ ≤ ∫⁻ x, ENNReal.ofReal (Real.pi ^ 2 / 4) * ENNReal.ofReal (fejerK ((∑ i : Fin N, x i) / (2 * H))) ∂μN := by
              refine lintegral_mono fun x => ?_
              by_cases hx : |∑ i : Fin N, x i| ≤ H
              · simp only [Set.indicator, mem_setOf_eq, hx, ↓reduceIte]
                rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
                refine ENNReal.ofReal_le_ofReal ?_
                have hhalf : |(∑ i : Fin N, x i) / (2 * H)| ≤ 1 / 2 := by
                  rw [abs_div, abs_of_pos (by positivity : 0 < 2 * H), div_le_iff₀ (by positivity)]
                  linarith
                have hKge := fejerK_ge_on_half hhalf
                have hsimp : Real.pi ^ 2 / 4 * (4 / Real.pi ^ 2) = 1 := by field_simp [Real.pi_ne_zero]
                nlinarith [Real.pi_pos]
              · simp [Set.indicator, hx]
    -- Fubini on `μN × ν2` evaluates `∫ fejerK ((∑ x_i)/(2H)) ∂μN ≤ ∫ ‖φ((p.1 - p.2)/(2H))‖^N ∂ν2`
    have hfub :
        ∫ x, fejerK ((∑ i : Fin N, x i) / (2 * H)) ∂μN ≤
          ∫ p : ℝ × ℝ, ‖charFunReal μ ((p.1 - p.2) / (2 * H))‖ ^ N ∂ν2 := by
      have hcompl :
          ((∫ x, fejerK ((∑ i : Fin N, x i) / (2 * H)) ∂μN : ℝ) : ℂ) =
            ∫ p : ℝ × ℝ, (charFunReal μ ((p.1 - p.2) / (2 * H))) ^ N ∂ν2 := by
        change Complex.ofRealCLM (∫ x, fejerK ((∑ i : Fin N, x i) / (2 * H)) ∂μN) = _
        rw [← Complex.ofRealCLM.integral_comp_comm hK_int]
        simp only [Complex.ofRealCLM_apply]
        have hpt_x : ∀ x : Fin N → ℝ,
            ((fejerK ((∑ i : Fin N, x i) / (2 * H)) : ℝ) : ℂ) =
              ∫ p : ℝ × ℝ, charE (((p.1 - p.2) / (2 * H)) * ∑ i : Fin N, x i) ∂ν2 := by
          intro x
          rw [fejerK_eq_double_integral ((∑ i : Fin N, x i) / (2 * H))]
          simp_rw [intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)]
          have hint_p : Integrable (fun p : ℝ × ℝ => charE ((p.1 - p.2) * ((∑ i : Fin N, x i) / (2 * H)))) ν2 :=
            Integrable.of_bound
              (continuous_charE.comp ((continuous_fst.sub continuous_snd).mul continuous_const)).aestronglyMeasurable
              1 (Eventually.of_forall fun _ => by simp [charE_norm])
          rw [← integral_prod _ hint_p]
          refine integral_congr_ae (Eventually.of_forall fun p => by try dsimp only; congr 1; ring)
        simp_rw [hpt_x]
        have hint_joint : Integrable (Function.uncurry fun (x : Fin N → ℝ) (p : ℝ × ℝ) =>
            charE (((p.1 - p.2) / (2 * H)) * ∑ i : Fin N, x i)) (μN.prod ν2) := by
          have hc : Continuous (fun q : (Fin N → ℝ) × (ℝ × ℝ) =>
              charE (((q.2.1 - q.2.2) / (2 * H)) * ∑ i : Fin N, q.1 i)) :=
            continuous_charE.comp
              ((((continuous_fst.comp continuous_snd).sub
                (continuous_snd.comp continuous_snd)).div_const (2 * H)).mul
                (continuous_finsetSum Finset.univ fun i _ =>
                  (continuous_apply i).comp continuous_fst))
          refine Integrable.of_bound hc.aestronglyMeasurable
            1 (Eventually.of_forall fun _ => by simp [Function.uncurry, charE_norm])
        rw [integral_integral_swap hint_joint]
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        try dsimp only
        have hprod : (fun x : Fin N → ℝ => charE (((p.1 - p.2) / (2 * H)) * ∑ i : Fin N, x i)) =
            fun x => ∏ i : Fin N, charE (((p.1 - p.2) / (2 * H)) * x i) := by
          funext x
          rw [Finset.mul_sum, charE_finset_sum]
        rw [hprod, integral_fintype_prod_eq_pow (fun y => charE (((p.1 - p.2) / (2 * H)) * y))]
        simp [charFunReal]
      have hre_le :
          ∫ x, fejerK ((∑ i : Fin N, x i) / (2 * H)) ∂μN ≤
            ‖((∫ x, fejerK ((∑ i : Fin N, x i) / (2 * H)) ∂μN : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
      refine hre_le.trans ?_
      rw [hcompl]
      calc ‖∫ p : ℝ × ℝ, (charFunReal μ ((p.1 - p.2) / (2 * H))) ^ N ∂ν2‖
          ≤ ∫ p : ℝ × ℝ, ‖(charFunReal μ ((p.1 - p.2) / (2 * H))) ^ N‖ ∂ν2 := norm_integral_le_integral_norm _
        _ = ∫ p : ℝ × ℝ, ‖charFunReal μ ((p.1 - p.2) / (2 * H))‖ ^ N ∂ν2 := by
            simp_rw [norm_pow]
    have hlt_N := hN₁ N ((le_max_left N₁ 1).trans hN)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun p => pow_nonneg (norm_nonneg _) N)] at hlt_N
    have hH_rew : (fun p : ℝ × ℝ => ‖charFunReal μ ((p.1 - p.2) / (2 * H))‖ ^ N) =
        fun p => ‖charFunReal μ ((p.1 - p.2) / (2 * R * Real.sqrt (N : ℝ)))‖ ^ N := by
      funext p; dsimp [H]; rw [mul_assoc]
    rw [hH_rew] at hfub
    refine hmaj.trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 := mul_le_mul_of_nonneg_left (hfub.trans hlt_N.le) (by positivity : 0 ≤ Real.pi ^ 2 / 4)
    have hsimp : Real.pi ^ 2 / 4 * (4 * δ / Real.pi ^ 2) = δ := by field_simp [Real.pi_ne_zero]
    linarith

/-! ### Part 2: Disjoint Flat Blocks and Obstruction (`relAntiConc_sqrtScale_obstruction`) -/

/-- Strong necessity & obstruction to Equation (1) and (A): if `μ` fails `E[X²] < ∞` or `E[X] = 0`,
then for every scale `K > 0` and constants `C, c > 0`, there exist `n ≥ 1`, unit `a`, and `b`
violating the bound at `γ = K √n`. -/
theorem relAntiConc_sqrtScale_obstruction (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hnd : IsNondegenerate μ) (hfail : ¬ (HasFiniteSecondMoment μ ∧ HasZeroMean μ))
    (K C c : ℝ) (hK : 0 < K) (hC : 0 < C) (hc : 0 < c) :
    ∃ (n : ℕ) (_ : 1 ≤ n) (a b : Fin n → ℝ) (_ : euclidNormSq a = 1),
      ENNReal.ofReal C *
        (ENNReal.ofReal (Real.sqrt (euclidNormSq b)) +
         (essentialLCD (K * Real.sqrt (n : ℝ)) a)⁻¹ +
         ENNReal.ofReal (Real.exp (-c * (K * Real.sqrt (n : ℝ)) ^ 2))) <
      Measure.pi (fun _ : Fin n => μ)
        { x : Fin n → ℝ | |dotProd a x| ≤ |dotProd b x| } := by
  -- Choose `m ≥ 4` large enough that `C * (1/m + 2/√m + 1/(c K² m)) < 1/6 + 1/6 + 1/6 = 1/2 ≤ 1 - 2/m`
  obtain ⟨m₁, hm₁⟩ := exists_nat_gt ((12 * C) ^ 2)
  obtain ⟨m₂, hm₂⟩ := exists_nat_gt (6 * C / (c * K ^ 2))
  set m : ℕ := max (max m₁ m₂) 4
  have hm_ge4 : 4 ≤ m := le_max_right _ _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hsqm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  -- Step 1: Pick `R_m > 0` with `ℙ(|(m^{-1/2}, ..., m^{-1/2}) · X| ≤ R_m) ≥ 1 - 1/m`
  set a_m : Fin m → ℝ := fun _ => (Real.sqrt (m : ℝ))⁻¹
  have hex_Rm : ∃ R_m : ℝ, 0 < R_m ∧
      Measure.pi (fun _ : Fin m => μ) { x : Fin m → ℝ | R_m < |dotProd a_m x| } ≤
        ENNReal.ofReal (1 / (m : ℝ)) := by
    set μm : Measure (Fin m → ℝ) := Measure.pi (fun _ : Fin m => μ)
    let S : ℕ → Set (Fin m → ℝ) := fun k => { x : Fin m → ℝ | |dotProd a_m x| ≤ (k : ℝ) + 1 }
    have hS_mono : Monotone S := by
      intro k₁ k₂ hk x hx
      dsimp [S] at hx ⊢
      exact hx.trans (by exact_mod_cast Nat.add_le_add_right hk 1)
    have hS_union : (⋃ k : ℕ, S k) = univ := by
      ext x
      simp only [mem_iUnion, mem_univ, iff_true, S, mem_setOf_eq]
      obtain ⟨k, hk⟩ := exists_nat_gt |dotProd a_m x|
      exact ⟨k, by linarith⟩
    have htend := tendsto_measure_iUnion_atTop (μ := μm) hS_mono
    rw [hS_union, measure_univ] at htend
    have hlt1 : ENNReal.ofReal (1 - 1 / (m : ℝ)) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith [div_pos one_pos hm_pos])
    have hev := (tendsto_order.mp htend).1 _ hlt1
    rw [eventually_atTop] at hev
    obtain ⟨k, hk⟩ := hev
    have hSk := hk k le_rfl
    refine ⟨(k : ℝ) + 1, by positivity, ?_⟩
    have hcompl : { x : Fin m → ℝ | (k : ℝ) + 1 < |dotProd a_m x| } = (S k)ᶜ := by
      ext x; simp [S]
    have hS_meas : MeasurableSet (S k) := by
      have hc1 : Continuous (fun x : Fin m → ℝ => |dotProd a_m x|) := by
        unfold dotProd
        exact continuous_abs.comp (continuous_finsetSum Finset.univ fun i _ =>
          continuous_const.mul (continuous_apply i))
      exact measurableSet_le hc1.measurable measurable_const
    rw [hcompl, measure_compl hS_meas (measure_ne_top _ _), measure_univ]
    have hsub_le : 1 - μm (S k) ≤ 1 - ENNReal.ofReal (1 - 1 / (m : ℝ)) :=
      tsub_le_tsub_left hSk.le 1
    refine hsub_le.trans_eq ?_
    have h1m : (0 : ℝ) ≤ 1 - 1 / (m : ℝ) := by
      have : 1 / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast (by omega : 1 ≤ m))
      linarith
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ h1m]
    congr 1; ring
  obtain ⟨R_m, hRm_pos, hRm_tail⟩ := hex_Rm
  -- Step 2: By Equation (E), pick `N ≥ 1` so `ℙ(|∑_{j < N} Y_j| ≤ m * R_m * √N) ≤ 1 / m`
  obtain ⟨N, hN_ge1, hN_all⟩ :=
    smallBall_flatSum_tendsto_zero μ hfail (mul_pos hm_pos hRm_pos) (1 / (m : ℝ)) (by positivity)
  have hN_small := hN_all N le_rfl
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_ge1
  have hsqN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  -- Step 3: Build disjoint flat vectors `a, b : Fin (m + N) → ℝ`
  set n : ℕ := m + N
  have hn_ge1 : 1 ≤ n := by omega
  set a : Fin n → ℝ := fun i => if i.val < m then (Real.sqrt (m : ℝ))⁻¹ else 0
  set b : Fin n → ℝ := fun i => if i.val < m then 0 else ((m : ℝ) * Real.sqrt (N : ℝ))⁻¹
  have ha_unit : euclidNormSq a = 1 := by
    unfold euclidNormSq
    have hcard : (Finset.univ.filter (fun i : Fin n => i.val < m)).card = m := by
      have hbij : (Finset.univ.filter (fun i : Fin n => i.val < m)).card =
          (Finset.univ : Finset (Fin m)).card := by
        refine Finset.card_nbij'
          (fun i => ⟨min i.val (m - 1), by omega⟩)
          (fun j => ⟨j.val, by omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; simp
        · intro j _; simp [j.isLt]
        · intro i hi
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          apply Fin.ext; dsimp only; omega
        · intro j _
          apply Fin.ext; dsimp only; have := j.isLt; omega
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    have hsplit :
        ∑ i : Fin n, (a i) ^ 2 =
          ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < m), ((Real.sqrt (m : ℝ))⁻¹) ^ 2 := by
      calc ∑ i : Fin n, (a i) ^ 2
          = ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < m), (a i) ^ 2 := by
            symm
            refine Finset.sum_subset
              (Finset.filter_subset (fun i : Fin n => i.val < m) Finset.univ) ?_
            intro i _ hnot
            have hge : ¬ i.val < m := by simpa using hnot
            simp [a, hge]
        _ = ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < m), ((Real.sqrt (m : ℝ))⁻¹) ^ 2 := by
            refine Finset.sum_congr rfl fun i hi => ?_
            simp [a, (Finset.mem_filter.mp hi).2]
    rw [hsplit, Finset.sum_const, hcard, nsmul_eq_mul, inv_pow, Real.sq_sqrt hm_pos.le,
      mul_inv_cancel₀ hm_pos.ne']
  have hb_norm : Real.sqrt (euclidNormSq b) = 1 / (m : ℝ) := by
    have hcard : (Finset.univ.filter (fun i : Fin n => ¬ i.val < m)).card = N := by
      have hbij : (Finset.univ.filter (fun i : Fin n => ¬ i.val < m)).card =
          (Finset.univ : Finset (Fin N)).card := by
        refine Finset.card_nbij'
          (fun i => ⟨i.val - m, by have := i.isLt; omega⟩)
          (fun j => ⟨m + j.val, by have := j.isLt; omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; simp
        · intro j _; simp
        · intro i hi
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          apply Fin.ext; dsimp only; omega
        · intro j _
          apply Fin.ext; dsimp only; omega
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    have hsq_b : euclidNormSq b = (1 / (m : ℝ)) ^ 2 := by
      unfold euclidNormSq
      have hsplit :
          ∑ i : Fin n, (b i) ^ 2 =
            ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val < m),
              (((m : ℝ) * Real.sqrt (N : ℝ))⁻¹) ^ 2 := by
        calc ∑ i : Fin n, (b i) ^ 2
            = ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val < m), (b i) ^ 2 := by
              symm
              refine Finset.sum_subset
                (Finset.filter_subset (fun i : Fin n => ¬ i.val < m) Finset.univ) ?_
              intro i _ hnot
              have hlt : i.val < m := by simpa using hnot
              simp [b, hlt]
          _ = ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val < m),
                (((m : ℝ) * Real.sqrt (N : ℝ))⁻¹) ^ 2 := by
              refine Finset.sum_congr rfl fun i hi => ?_
              simp [b, (Finset.mem_filter.mp hi).2]
      rw [hsplit, Finset.sum_const, hcard, nsmul_eq_mul, inv_pow, mul_pow,
        Real.sq_sqrt hN_pos.le]
      field_simp [hm_pos.ne', hN_pos.ne']
    rw [hsq_b, Real.sqrt_sq (by positivity)]
  -- Step 4: Flat-block LCD lower bound `essentialLCD γ a ≥ √m / 2` for EVERY `γ`
  have hLCD_ge : ∀ γ : ℝ, ENNReal.ofReal (Real.sqrt (m : ℝ) / 2) ≤ essentialLCD γ a := by
    intro γ
    unfold essentialLCD
    refine le_sInf ?_
    rintro r ⟨t, ⟨ht_pos, z, _, h100⟩, rfl⟩
    refine ENNReal.ofReal_le_ofReal ?_
    by_contra hlt
    push Not at hlt
    have hround0 : ∀ i : Fin n, round (t * a i) = 0 := by
      intro i
      dsimp [a]
      by_cases hi : i.val < m
      · simp only [hi, ↓reduceIte]
        rw [round_eq_zero_iff, mem_Ico]
        have hpos_ta : 0 ≤ t * (Real.sqrt (m : ℝ))⁻¹ := by positivity
        have hlt_half : t * (Real.sqrt (m : ℝ))⁻¹ < 1 / 2 := by
          rw [← div_eq_mul_inv, div_lt_iff₀ hsqm_pos]; linarith
        exact ⟨by linarith, hlt_half⟩
      · simp only [hi, ↓reduceIte, mul_zero]; simp
    have hdist_eq : distToIntVecSq (fun i => t * a i) = t ^ 2 := by
      unfold distToIntVecSq euclidNormSq
      have h1 : ∀ i : Fin n, (t * a i - (round (t * a i) : ℝ)) ^ 2 = t ^ 2 * (a i) ^ 2 := by
        intro i; rw [hround0 i]; simp [mul_pow]
      simp_rw [h1, ← Finset.mul_sum]
      have : ∑ i : Fin n, (a i) ^ 2 = 1 := ha_unit
      rw [this, mul_one]
    have hle_dist := distToIntVecSq_le_of_int (fun i => t * a i) z
    rw [hdist_eq] at hle_dist
    nlinarith [sq_pos_of_pos ht_pos]
  -- Step 5: Lower-bound `ℙ(|a · X| ≤ |b · X|) ≥ 1 - 2 / m` via coordinate split `Fin (m + N) ≃ Fin m ⊕ Fin N`
  have hprob_ge :
      ENNReal.ofReal (1 - 2 / (m : ℝ)) ≤
        Measure.pi (fun _ : Fin n => μ)
          { x : Fin n → ℝ | |dotProd a x| ≤ |dotProd b x| } := by
    set μn : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => μ)
    set E₁ : Set (Fin n → ℝ) := { x : Fin n → ℝ | R_m < |dotProd a x| }
    set E₂ : Set (Fin n → ℝ) := { x : Fin n → ℝ | |dotProd b x| ≤ R_m }
    have hsub_compl : { x : Fin n → ℝ | |dotProd a x| ≤ |dotProd b x| }ᶜ ⊆ E₁ ∪ E₂ := by
      intro x hx
      simp only [mem_compl_iff, mem_setOf_eq, not_le] at hx
      by_cases h1 : R_m < |dotProd a x|
      · exact Or.inl h1
      · push Not at h1
        exact Or.inr (hx.le.trans h1)
    -- Pushforward of first `m` coordinates equals `Measure.pi (fun _ : Fin m => μ)`
    have hmap1 : Measure.map (fun (x : Fin n → ℝ) (i : Fin m) => x (Fin.castAdd N i)) μn =
        Measure.pi (fun _ : Fin m => μ) := by
      have hind : iIndepFun (fun (i : Fin m) (x : Fin n → ℝ) => x (Fin.castAdd N i)) μn := by
        have hfull : iIndepFun (fun (k : Fin n) (x : Fin n → ℝ) => x k) μn :=
          iIndepFun_pi (fun _ => aemeasurable_id)
        exact hfull.precomp (Fin.castAdd_injective m N)
      rw [hind.map_fun_eq_pi_map (fun i => (measurable_pi_apply _).aemeasurable)]
      congr 1; funext i
      exact (measurePreserving_eval (μ := fun _ : Fin n => μ) (Fin.castAdd N i)).map_eq
    -- Pushforward of last `N` coordinates equals `Measure.pi (fun _ : Fin N => μ)`
    have hmap2 : Measure.map (fun (x : Fin n → ℝ) (j : Fin N) => x (Fin.natAdd m j)) μn =
        Measure.pi (fun _ : Fin N => μ) := by
      have hind : iIndepFun (fun (j : Fin N) (x : Fin n → ℝ) => x (Fin.natAdd m j)) μn := by
        have hfull : iIndepFun (fun (k : Fin n) (x : Fin n → ℝ) => x k) μn :=
          iIndepFun_pi (fun _ => aemeasurable_id)
        exact hfull.precomp (fun j₁ j₂ h => Fin.ext (by
          have hv := congr_arg Fin.val h
          simp only [Fin.natAdd] at hv
          omega))
      rw [hind.map_fun_eq_pi_map (fun j => (measurable_pi_apply _).aemeasurable)]
      congr 1; funext j
      exact (measurePreserving_eval (μ := fun _ : Fin n => μ) (Fin.natAdd m j)).map_eq
    have hdot_a : ∀ x : Fin n → ℝ,
        dotProd a x = dotProd a_m (fun i : Fin m => x (Fin.castAdd N i)) := by
      intro x
      unfold dotProd
      rw [Fin.sum_univ_add]
      have h2' : ∑ j : Fin N, a (Fin.natAdd m j) * x (Fin.natAdd m j) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hnot : ¬ (Fin.natAdd m j).val < m := by simp
        simp [a, hnot]
      rw [h2', add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [a, a_m, i.isLt]
    have hdot_b : ∀ x : Fin n → ℝ,
        dotProd b x = ((m : ℝ) * Real.sqrt (N : ℝ))⁻¹ * ∑ j : Fin N, x (Fin.natAdd m j) := by
      intro x
      unfold dotProd
      rw [Fin.sum_univ_add]
      have h1' : ∑ i : Fin m, b (Fin.castAdd N i) * x (Fin.castAdd N i) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [b, i.isLt]
      rw [h1', zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hnot : ¬ (Fin.natAdd m j).val < m := by simp
      simp [b, hnot]
    have hE₁_le : μn E₁ ≤ ENNReal.ofReal (1 / (m : ℝ)) := by
      have hmeas1 : MeasurableSet { y : Fin m → ℝ | R_m < |dotProd a_m y| } := by
        have hc1 : Continuous (fun y : Fin m → ℝ => |dotProd a_m y|) := by
          unfold dotProd
          exact continuous_abs.comp (continuous_finsetSum Finset.univ fun i _ =>
            continuous_const.mul (continuous_apply i))
        exact measurableSet_lt measurable_const hc1.measurable
      have hpre : E₁ = (fun (x : Fin n → ℝ) (i : Fin m) => x (Fin.castAdd N i)) ⁻¹'
          { y : Fin m → ℝ | R_m < |dotProd a_m y| } := by
        ext x; simp [E₁, hdot_a x]
      rw [hpre, ← Measure.map_apply (Measurable.of_eval fun i => measurable_pi_apply _) hmeas1, hmap1]
      exact hRm_tail
    have hE₂_le : μn E₂ ≤ ENNReal.ofReal (1 / (m : ℝ)) := by
      have hmeas2 : MeasurableSet { y : Fin N → ℝ | |∑ j : Fin N, y j| ≤ (m : ℝ) * R_m * Real.sqrt (N : ℝ) } :=
        measurableSet_le (continuous_abs.comp (continuous_finsetSum Finset.univ fun j _ => continuous_apply j)).measurable measurable_const
      have hpre : E₂ = (fun (x : Fin n → ℝ) (j : Fin N) => x (Fin.natAdd m j)) ⁻¹'
          { y : Fin N → ℝ | |∑ j : Fin N, y j| ≤ (m : ℝ) * R_m * Real.sqrt (N : ℝ) } := by
        ext x
        simp only [E₂, mem_setOf_eq, mem_preimage, hdot_b x, abs_mul,
          abs_of_pos (inv_pos.mpr (mul_pos hm_pos hsqN_pos))]
        rw [inv_mul_le_iff₀ (mul_pos hm_pos hsqN_pos)]
        constructor <;> intro h <;> linarith
      rw [hpre, ← Measure.map_apply (Measurable.of_eval fun j => measurable_pi_apply _) hmeas2, hmap2]
      exact hN_small
    have hmeas_evt : MeasurableSet { x : Fin n → ℝ | |dotProd a x| ≤ |dotProd b x| } := by
      have hc1 : Continuous (fun x : Fin n → ℝ => |dotProd a x|) := by
        unfold dotProd
        exact continuous_abs.comp (continuous_finsetSum Finset.univ fun i _ =>
          continuous_const.mul (continuous_apply i))
      have hc2 : Continuous (fun x : Fin n → ℝ => |dotProd b x|) := by
        unfold dotProd
        exact continuous_abs.comp (continuous_finsetSum Finset.univ fun i _ =>
          continuous_const.mul (continuous_apply i))
      exact measurableSet_le hc1.measurable hc2.measurable
    have hcompl_le : μn { x : Fin n → ℝ | |dotProd a x| ≤ |dotProd b x| }ᶜ ≤
        ENNReal.ofReal (2 / (m : ℝ)) := by
      calc μn { x | |dotProd a x| ≤ |dotProd b x| }ᶜ
          ≤ μn (E₁ ∪ E₂) := measure_mono hsub_compl
        _ ≤ μn E₁ + μn E₂ := measure_union_le _ _
        _ ≤ ENNReal.ofReal (1 / (m : ℝ)) + ENNReal.ofReal (1 / (m : ℝ)) := add_le_add hE₁_le hE₂_le
        _ = ENNReal.ofReal (2 / (m : ℝ)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    have htot : μn { x | |dotProd a x| ≤ |dotProd b x| } +
        μn { x | |dotProd a x| ≤ |dotProd b x| }ᶜ = 1 := by
      rw [← measure_union disjoint_compl_right hmeas_evt.compl, union_compl_self, measure_univ]
    have h12 : ENNReal.ofReal (1 - 2 / (m : ℝ)) + ENNReal.ofReal (2 / (m : ℝ)) = 1 := by
      have hge0 : 0 ≤ 1 - 2 / (m : ℝ) := by
        have : 2 / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast (by omega : 2 ≤ m))
        linarith
      rw [← ENNReal.ofReal_add hge0 (by positivity), sub_add_cancel, ENNReal.ofReal_one]
    have hsum_le :
        ENNReal.ofReal (1 - 2 / (m : ℝ)) + μn { x | |dotProd a x| ≤ |dotProd b x| }ᶜ ≤
          μn { x | |dotProd a x| ≤ |dotProd b x| } + μn { x | |dotProd a x| ≤ |dotProd b x| }ᶜ := by
      rw [htot, ← h12]
      exact add_le_add_right hcompl_le _
    exact (ENNReal.add_le_add_iff_right (measure_ne_top _ _)).mp hsum_le
  -- Step 6: Show RHS `< 1 / 2 ≤ 1 - 2 / m ≤ ℙ(|a · X| ≤ |b · X|)`
  refine ⟨n, hn_ge1, a, b, ha_unit, ?_⟩
  refine lt_of_lt_of_le ?_ hprob_ge
  have hDinv_le : (essentialLCD (K * Real.sqrt (n : ℝ)) a)⁻¹ ≤
      ENNReal.ofReal (2 / Real.sqrt (m : ℝ)) := by
    have h1 := ENNReal.inv_le_inv.mpr (hLCD_ge (K * Real.sqrt (n : ℝ)))
    rw [← ENNReal.ofReal_inv_of_pos (by positivity)] at h1
    simpa [inv_div] using h1
  have hexp_le : Real.exp (-c * (K * Real.sqrt (n : ℝ)) ^ 2) ≤ (c * K ^ 2 * (m : ℝ))⁻¹ := by
    have hn_ge_m : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.le_add_right m N)
    have harg : c * K ^ 2 * (m : ℝ) ≤ c * (K * Real.sqrt (n : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ))]
      nlinarith [mul_pos hc (sq_pos_of_pos hK)]
    have h1 : c * K ^ 2 * (m : ℝ) ≤ Real.exp (c * K ^ 2 * (m : ℝ)) := by
      have := Real.add_one_le_exp (c * K ^ 2 * (m : ℝ)); linarith
    calc Real.exp (-c * (K * Real.sqrt (n : ℝ)) ^ 2)
        ≤ Real.exp (-(c * K ^ 2 * (m : ℝ))) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (c * K ^ 2 * (m : ℝ)))⁻¹ := Real.exp_neg _
      _ ≤ (c * K ^ 2 * (m : ℝ))⁻¹ := inv_anti₀ (by positivity) h1
  have hrhs_le :
      ENNReal.ofReal C *
        (ENNReal.ofReal (Real.sqrt (euclidNormSq b)) +
         (essentialLCD (K * Real.sqrt (n : ℝ)) a)⁻¹ +
         ENNReal.ofReal (Real.exp (-c * (K * Real.sqrt (n : ℝ)) ^ 2))) ≤
      ENNReal.ofReal (C * (1 / (m : ℝ) + 2 / Real.sqrt (m : ℝ) + (c * K ^ 2 * (m : ℝ))⁻¹)) := by
    rw [hb_norm, ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    exact mul_le_mul_right (add_le_add (add_le_add le_rfl hDinv_le) (ENNReal.ofReal_le_ofReal hexp_le)) _
  refine hrhs_le.trans_lt ?_
  have h12_pos : 0 < 1 - 2 / (m : ℝ) := by
    have : 2 / (m : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hm_pos two_pos]
      have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge4
      linarith
    linarith
  rw [ENNReal.ofReal_lt_ofReal_iff h12_pos]
  -- Check each of the 3 summands is `< 1 / 6`, so `C * (1/m + 2/√m + 1/(c K² m)) < 1/2`
  have hsqm_gt : 12 * C < Real.sqrt (m : ℝ) := by
    have h1 : (12 * C) ^ 2 < (m : ℝ) :=
      hm₁.trans_le (by exact_mod_cast (le_max_left m₁ m₂).trans (le_max_left _ 4))
    have h2 := Real.sqrt_lt_sqrt (sq_nonneg _) h1
    rwa [Real.sqrt_sq (by positivity)] at h2
  have hm_ge_sqm : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
    have hsq : Real.sqrt (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by
      rw [Real.sq_sqrt hm_pos.le]
      have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge4
      nlinarith
    nlinarith [Real.sqrt_nonneg (m : ℝ)]
  have ht1 : C * (1 / (m : ℝ)) < 1 / 6 := by
    rw [mul_one_div, div_lt_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 6)]; linarith
  have ht2 : C * (2 / Real.sqrt (m : ℝ)) < 1 / 6 := by
    rw [mul_div_assoc', div_lt_div_iff₀ hsqm_pos (by norm_num : (0 : ℝ) < 6)]; linarith
  have ht3 : C * (c * K ^ 2 * (m : ℝ))⁻¹ < 1 / 6 := by
    have h1 : 6 * C / (c * K ^ 2) < (m : ℝ) :=
      hm₂.trans_le (by exact_mod_cast (le_max_right m₁ m₂).trans (le_max_left _ 4))
    have h2 : 6 * C < c * K ^ 2 * (m : ℝ) := by
      have := (div_lt_iff₀ (by positivity : 0 < c * K ^ 2)).mp h1
      linarith
    rw [← div_eq_mul_inv, div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 6)]
    linarith
  have hhalf : 1 / 2 ≤ 1 - 2 / (m : ℝ) := by
    have : 2 / (m : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hm_pos two_pos]
      have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge4
      linarith
    linarith
  have htot_lt : C * (1 / (m : ℝ) + 2 / Real.sqrt (m : ℝ) + (c * K ^ 2 * (m : ℝ))⁻¹) < 1 / 2 := by
    have : C * (1 / (m : ℝ) + 2 / Real.sqrt (m : ℝ) + (c * K ^ 2 * (m : ℝ))⁻¹) =
        C * (1 / (m : ℝ)) + C * (2 / Real.sqrt (m : ℝ)) + C * (c * K ^ 2 * (m : ℝ))⁻¹ := by ring
    linarith
  linarith

/-! ### Part 3: Headline Characterization (`relAntiConc_iff_zeroMean_finiteSecondMoment`) -/

/-- Main Theorem: Exact moment characterization for parameterized relative anti-concentration
(`arXiv:1612.09045v2`, Theorem 7 / inequality `(A)`; the `γ = K √n` Equation (1) bridge is proved
separately in `relAntiConc_sqrtScale_absorbs_exp` and `relAntiConc_sqrtScale_obstruction`). -/
theorem relAntiConc_iff_zeroMean_finiteSecondMoment (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hnd : IsNondegenerate μ) :
    (∃ C c : ℝ, SatisfiesRelAntiConc μ C c) ↔ HasFiniteSecondMoment μ ∧ HasZeroMean μ := by
  constructor
  · rintro ⟨C, c, hC, hc, hRAC⟩
    by_contra hfail
    obtain ⟨n, hn, a, b, ha, hviol⟩ :=
      relAntiConc_sqrtScale_obstruction μ hnd hfail 1 C c one_pos hC hc
    have hγ_pos : 0 < 1 * Real.sqrt (n : ℝ) := by
      rw [one_mul]; exact Real.sqrt_pos.mpr (by exact_mod_cast hn)
    exact not_lt_of_ge (hRAC n hn a b ha (1 * Real.sqrt (n : ℝ)) hγ_pos) hviol
  · rintro ⟨h2, h0⟩
    exact relAntiConc_of_zeroMean_finiteSecondMoment μ hnd h2 h0

/-! ### Part 4: Concrete Centered Symmetric Integrable Counterexample (`symmetricPowerLaw`) -/

/-- Explicit centered symmetric integrable nondegenerate counterexample `(3/4)|x|^{-5/2}` on
`|x| ≥ 1`: has infinite second moment and fails `SatisfiesRelAntiConc` (inequality `(A)`);
combining its conjuncts with `relAntiConc_sqrtScale_obstruction` refutes normalized Equation (1) /
unrestricted Conjecture (1) at every scale `γ = K √n` (`K > 0`). -/
theorem symmetricPowerLaw_refutes_conjecture :
    IsProbabilityMeasure symmetricPowerLaw ∧
    IsNondegenerate symmetricPowerLaw ∧
    Measure.map Neg.neg symmetricPowerLaw = symmetricPowerLaw ∧
    HasZeroMean symmetricPowerLaw ∧
    ¬ HasFiniteSecondMoment symmetricPowerLaw ∧
    ¬ ∃ C c : ℝ, SatisfiesRelAntiConc symmetricPowerLaw C c := by
  set dens : ℝ → ℝ≥0∞ := fun x =>
    if 1 ≤ |x| then ENNReal.ofReal ((3 / 4 : ℝ) * |x| ^ (-(5 / 2 : ℝ))) else 0
  have hdens_meas : Measurable dens := by
    have hS : MeasurableSet { x : ℝ | (1 : ℝ) ≤ |x| } :=
      measurableSet_le measurable_const continuous_abs.measurable
    have hrew : dens = fun x : ℝ =>
        if 1 ≤ |x| then ENNReal.ofReal ((3 / 4 : ℝ) * Real.exp (Real.log |x| * -(5 / 2 : ℝ))) else 0 := by
      funext x; dsimp [dens]
      split_ifs with hx
      · rw [Real.rpow_def_of_pos (lt_of_lt_of_le zero_lt_one hx)]
      · rfl
    rw [hrew]
    refine Measurable.ite hS ?_ measurable_const
    exact ENNReal.continuous_ofReal.measurable.comp
      (measurable_const.mul (Real.continuous_exp.measurable.comp
        ((Real.measurable_log.comp continuous_abs.measurable).mul_const _)))
  have hdens_even : ∀ x : ℝ, dens (-x) = dens x := by
    intro x; simp [dens]
  have hneg_emb : MeasurableEmbedding (Neg.neg : ℝ → ℝ) :=
    (Homeomorph.neg ℝ).measurableEmbedding
  have hsym_eq : symmetricPowerLaw = volume.withDensity dens := rfl
  -- Symmetry under negation
  have hsymm : Measure.map Neg.neg symmetricPowerLaw = symmetricPowerLaw := by
    ext s hs
    rw [Measure.map_apply measurable_neg hs, hsym_eq,
      withDensity_apply _ (measurable_neg hs), withDensity_apply _ hs]
    have hmp : MeasurePreserving Neg.neg (volume : Measure ℝ) volume :=
      Measure.measurePreserving_neg volume
    have hpre : ∫⁻ x in Neg.neg ⁻¹' s, dens x ∂volume = ∫⁻ x in s, dens (-x) ∂volume := by
      have h1 := hmp.setLIntegral_comp_preimage_emb hneg_emb (fun x => dens (-x)) s
      have hrew : ∀ x : ℝ, dens (-(-x)) = dens x := fun x => by simp
      simp_rw [hrew] at h1
      exact h1
    rw [hpre]
    simp_rw [hdens_even]
  -- Integral on `Ioi 1` equals `1 / 2`
  have hIoi_half : ∫⁻ x in Ioi (1 : ℝ), dens x ∂volume = ENNReal.ofReal (1 / 2) := by
    have hcongr : ∫⁻ x in Ioi (1 : ℝ), dens x ∂volume =
        ∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal ((3 / 4 : ℝ) * x ^ (-(5 / 2 : ℝ))) ∂volume := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx_pos : 0 < x := zero_lt_one.trans hx
      have hx_le : (1 : ℝ) ≤ x := hx.le
      dsimp only [dens]
      rw [abs_of_pos hx_pos, if_pos hx_le]
    rw [hcongr]
    have hint : IntegrableOn (fun x : ℝ => (3 / 4 : ℝ) * x ^ (-(5 / 2 : ℝ))) (Ioi (1 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul (3 / 4 : ℝ)
    have heval : ∫ x in Ioi (1 : ℝ), (3 / 4 : ℝ) * x ^ (-(5 / 2 : ℝ)) = 1 / 2 := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one, Real.one_rpow]
      norm_num
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_mem measurableSet_Ioi).mono fun x hx =>
        mul_nonneg (by norm_num) (Real.rpow_nonneg (zero_lt_one.trans hx).le _)), heval]
  -- `IsProbabilityMeasure symmetricPowerLaw`
  have hprob : IsProbabilityMeasure symmetricPowerLaw := by
    constructor
    rw [hsym_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hsplit : (univ : Set ℝ) = (Iio (-1 : ℝ) ∪ Icc (-1 : ℝ) 1) ∪ Ioi (1 : ℝ) := by
      ext x; simp only [mem_univ, mem_union, mem_Iio, mem_Icc, mem_Ioi, true_iff]
      rcases lt_or_ge x (-1 : ℝ) with h1 | h1
      · exact Or.inl (Or.inl h1)
      · rcases le_or_gt x (1 : ℝ) with h2 | h2
        · exact Or.inl (Or.inr ⟨h1, h2⟩)
        · exact Or.inr h2
    have hdisj1 : Disjoint (Iio (-1 : ℝ) ∪ Icc (-1 : ℝ) 1) (Ioi (1 : ℝ)) := by
      rw [Set.disjoint_left]; intro x h1 h2
      simp only [mem_union, mem_Iio, mem_Icc, mem_Ioi] at h1 h2
      rcases h1 with h1 | ⟨_, h1⟩ <;> linarith
    have hdisj2 : Disjoint (Iio (-1 : ℝ)) (Icc (-1 : ℝ) 1) := by
      rw [Set.disjoint_left]; intro x h1 h2
      simp only [mem_Iio, mem_Icc] at h1 h2
      linarith
    rw [← setLIntegral_univ, hsplit, lintegral_union measurableSet_Ioi hdisj1,
      lintegral_union measurableSet_Icc hdisj2]
    have hmid : ∫⁻ x in Icc (-1 : ℝ) 1, dens x ∂volume = 0 := by
      have hae : volume.restrict (Icc (-1 : ℝ) 1) = volume.restrict (Ioo (-1 : ℝ) 1) :=
        Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
      rw [hae]
      calc ∫⁻ x in Ioo (-1 : ℝ) 1, dens x ∂volume
          = ∫⁻ _ in Ioo (-1 : ℝ) 1, (0 : ℝ≥0∞) ∂volume := by
            refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
            have hnot : ¬ (1 : ℝ) ≤ |x| := by
              rw [not_le, abs_lt]; exact ⟨hx.1, hx.2⟩
            dsimp only [dens]; rw [if_neg hnot]
        _ = 0 := by simp
    have hleft : ∫⁻ x in Iio (-1 : ℝ), dens x ∂volume = ENNReal.ofReal (1 / 2) := by
      have hmp : MeasurePreserving Neg.neg (volume : Measure ℝ) volume :=
        Measure.measurePreserving_neg volume
      have hpre : Neg.neg ⁻¹' Ioi (1 : ℝ) = Iio (-1 : ℝ) := by
        ext x; simp only [mem_preimage, mem_Ioi, mem_Iio]; constructor <;> intro h <;> linarith
      have h1 := hmp.setLIntegral_comp_preimage_emb hneg_emb
        dens (Ioi (1 : ℝ))
      rw [hpre] at h1
      simp_rw [hdens_even] at h1
      rw [h1, hIoi_half]
    rw [hleft, hmid, hIoi_half, add_zero, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.ofReal_one]
  haveI : IsProbabilityMeasure symmetricPowerLaw := hprob
  -- `IsNondegenerate symmetricPowerLaw`
  have hnd : IsNondegenerate symmetricPowerLaw := by
    intro c
    rw [hsym_eq, withDensity_apply _ (measurableSet_singleton c),
      Measure.restrict_eq_zero.mpr Real.volume_singleton, lintegral_zero_measure]
    exact zero_lt_one
  -- `HasZeroMean symmetricPowerLaw`
  have h0 : HasZeroMean symmetricPowerLaw := by
    have hint : Integrable (fun x : ℝ => x) symmetricPowerLaw := by
      refine ⟨continuous_id.aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral
      change ∫⁻ a : ℝ, ‖id a‖ₑ ∂symmetricPowerLaw < ⊤
      rw [hsym_eq, lintegral_withDensity_eq_lintegral_mul volume hdens_meas
        measurable_id.enorm]
      simp only [Pi.mul_apply, id_eq]
      have hsplit : (univ : Set ℝ) = (Iio (-1 : ℝ) ∪ Icc (-1 : ℝ) 1) ∪ Ioi (1 : ℝ) := by
        ext x; simp only [mem_univ, mem_union, mem_Iio, mem_Icc, mem_Ioi, true_iff]
        rcases lt_or_ge x (-1 : ℝ) with h1 | h1
        · exact Or.inl (Or.inl h1)
        · rcases le_or_gt x (1 : ℝ) with h2 | h2
          · exact Or.inl (Or.inr ⟨h1, h2⟩)
          · exact Or.inr h2
      have hdisj1 : Disjoint (Iio (-1 : ℝ) ∪ Icc (-1 : ℝ) 1) (Ioi (1 : ℝ)) := by
        rw [Set.disjoint_left]; intro x h1 h2
        simp only [mem_union, mem_Iio, mem_Icc, mem_Ioi] at h1 h2
        rcases h1 with h1 | ⟨_, h1⟩ <;> linarith
      have hdisj2 : Disjoint (Iio (-1 : ℝ)) (Icc (-1 : ℝ) 1) := by
        rw [Set.disjoint_left]; intro x h1 h2
        simp only [mem_Iio, mem_Icc] at h1 h2
        linarith
      rw [← setLIntegral_univ, hsplit, lintegral_union measurableSet_Ioi hdisj1,
        lintegral_union measurableSet_Icc hdisj2]
      have hIoi_fin : ∫⁻ x in Ioi (1 : ℝ), dens x * ‖x‖ₑ ∂volume = ENNReal.ofReal (3 / 2) := by
        have hcongr : ∫⁻ x in Ioi (1 : ℝ), dens x * ‖x‖ₑ ∂volume =
            ∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal ((3 / 4 : ℝ) * x ^ (-(3 / 2 : ℝ))) ∂volume := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
          have hx_pos : 0 < x := zero_lt_one.trans hx
          have hx_le : (1 : ℝ) ≤ x := hx.le
          dsimp only [dens]
          rw [abs_of_pos hx_pos, if_pos hx_le, Real.enorm_eq_ofReal hx_pos.le,
            ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (Real.rpow_nonneg hx_pos.le _))]
          congr 1
          calc (3 / 4 : ℝ) * x ^ (-(5 / 2 : ℝ)) * x
              = (3 / 4 : ℝ) * (x ^ (-(5 / 2 : ℝ)) * x ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
            _ = (3 / 4 : ℝ) * x ^ (-(5 / 2 : ℝ) + 1) := by rw [← Real.rpow_add hx_pos]
            _ = (3 / 4 : ℝ) * x ^ (-(3 / 2 : ℝ)) := by norm_num
        rw [hcongr]
        have hint32 : IntegrableOn (fun x : ℝ => (3 / 4 : ℝ) * x ^ (-(3 / 2 : ℝ))) (Ioi (1 : ℝ)) volume :=
          (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul (3 / 4 : ℝ)
        have heval32 : ∫ x in Ioi (1 : ℝ), (3 / 4 : ℝ) * x ^ (-(3 / 2 : ℝ)) = 3 / 2 := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one, Real.one_rpow]
          norm_num
        rw [← ofReal_integral_eq_lintegral_ofReal hint32
          ((ae_restrict_mem measurableSet_Ioi).mono fun x hx =>
            mul_nonneg (by norm_num) (Real.rpow_nonneg (zero_lt_one.trans hx).le _)), heval32]
      have hmid0 : ∫⁻ x in Icc (-1 : ℝ) 1, dens x * ‖x‖ₑ ∂volume = 0 := by
        have hae : volume.restrict (Icc (-1 : ℝ) 1) = volume.restrict (Ioo (-1 : ℝ) 1) :=
          Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
        rw [hae]
        calc ∫⁻ x in Ioo (-1 : ℝ) 1, dens x * ‖x‖ₑ ∂volume
            = ∫⁻ _ in Ioo (-1 : ℝ) 1, (0 : ℝ≥0∞) ∂volume := by
              refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
              have hnot : ¬ (1 : ℝ) ≤ |x| := by rw [not_le, abs_lt]; exact ⟨hx.1, hx.2⟩
              dsimp only [dens]; rw [if_neg hnot, zero_mul]
          _ = 0 := by simp
      have hleft_fin : ∫⁻ x in Iio (-1 : ℝ), dens x * ‖x‖ₑ ∂volume = ENNReal.ofReal (3 / 2) := by
        have hmp : MeasurePreserving Neg.neg (volume : Measure ℝ) volume :=
          Measure.measurePreserving_neg volume
        have hpre : Neg.neg ⁻¹' Ioi (1 : ℝ) = Iio (-1 : ℝ) := by
          ext x; simp only [mem_preimage, mem_Ioi, mem_Iio]; constructor <;> intro h <;> linarith
        have h1 := hmp.setLIntegral_comp_preimage_emb hneg_emb
          (fun x => dens x * ‖x‖ₑ) (Ioi (1 : ℝ))
        rw [hpre] at h1
        have heven : ∀ x : ℝ, dens (-x) * ‖-x‖ₑ = dens x * ‖x‖ₑ := fun x => by
          rw [hdens_even, Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, abs_neg]
        simp_rw [heven] at h1
        rw [h1, hIoi_fin]
      rw [hleft_fin, hmid0, hIoi_fin, add_zero]
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩
    refine ⟨hint, ?_⟩
    have hneg_eq : ∫ x : ℝ, x ∂symmetricPowerLaw = -(∫ x : ℝ, x ∂symmetricPowerLaw) := by
      have h1 : ∫ x : ℝ, x ∂(Measure.map Neg.neg symmetricPowerLaw) =
          ∫ x : ℝ, (-x) ∂symmetricPowerLaw :=
        integral_map measurable_neg.aemeasurable continuous_id.aestronglyMeasurable
      rw [hsymm, integral_neg] at h1
      exact h1
    linarith
  -- `¬ HasFiniteSecondMoment symmetricPowerLaw`
  have hnot2 : ¬ HasFiniteSecondMoment symmetricPowerLaw := by
    intro h2
    have hfin := h2.2
    unfold HasFiniteIntegral at hfin
    rw [hsym_eq, lintegral_withDensity_eq_lintegral_mul volume hdens_meas
      (continuous_pow 2).measurable.enorm] at hfin
    simp only [Pi.mul_apply] at hfin
    have hIoi_le : ∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal ((3 / 4 : ℝ) * x ^ (-(1 / 2 : ℝ))) ∂volume < ⊤ := by
      refine lt_of_le_of_lt ?_ hfin
      have hcongr : ∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal ((3 / 4 : ℝ) * x ^ (-(1 / 2 : ℝ))) ∂volume =
          ∫⁻ x in Ioi (1 : ℝ), dens x * ‖x ^ 2‖ₑ ∂volume := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
        have hx_pos : 0 < x := zero_lt_one.trans hx
        have hx_le : (1 : ℝ) ≤ x := hx.le
        dsimp only [dens]
        rw [abs_of_pos hx_pos, if_pos hx_le, Real.enorm_eq_ofReal (sq_nonneg x),
          ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (Real.rpow_nonneg hx_pos.le _))]
        congr 1
        calc (3 / 4 : ℝ) * x ^ (-(1 / 2 : ℝ))
            = (3 / 4 : ℝ) * x ^ (-(5 / 2 : ℝ) + 2) := by norm_num
          _ = (3 / 4 : ℝ) * (x ^ (-(5 / 2 : ℝ)) * x ^ (2 : ℝ)) := by rw [Real.rpow_add hx_pos]
          _ = (3 / 4 : ℝ) * x ^ (-(5 / 2 : ℝ)) * x ^ 2 := by rw [Real.rpow_two]; ring
      rw [hcongr]
      exact setLIntegral_le_lintegral _ _
    have hint_bad : IntegrableOn (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) (Ioi (1 : ℝ)) volume := by
      have h34 : IntegrableOn (fun x : ℝ => (3 / 4 : ℝ) * x ^ (-(1 / 2 : ℝ))) (Ioi (1 : ℝ)) volume := by
        refine ⟨ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi, ?_⟩
        · exact continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun x hx =>
            Or.inl (zero_lt_one.trans hx).ne')
        · unfold HasFiniteIntegral
          have hrew :
              ∫⁻ x in Ioi (1 : ℝ), ‖(3 / 4 : ℝ) * x ^ (-(1 / 2 : ℝ))‖ₑ ∂volume =
                ∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal ((3 / 4 : ℝ) * x ^ (-(1 / 2 : ℝ))) ∂volume := by
            refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
            exact Real.enorm_eq_ofReal (mul_nonneg (by norm_num)
              (Real.rpow_nonneg (zero_lt_one.trans hx).le _))
          rw [hrew]
          exact hIoi_le
      have hmul := h34.const_mul (4 / 3 : ℝ)
      have hrew : (fun x : ℝ => (4 / 3 : ℝ) * ((3 / 4 : ℝ) * x ^ (-(1 / 2 : ℝ)))) =
          fun x => x ^ (-(1 / 2 : ℝ)) := by funext x; ring
      rwa [hrew] at hmul
    exact not_integrableOn_Ioi_rpow_of_neg_one_le (by norm_num : (-1 : ℝ) ≤ -(1 / 2)) hint_bad
  have hnot_rac : ¬ ∃ C c : ℝ, SatisfiesRelAntiConc symmetricPowerLaw C c := by
    intro hex
    have := (relAntiConc_iff_zeroMean_finiteSecondMoment symmetricPowerLaw hnd).mp hex
    exact hnot2 this.1
  exact ⟨hprob, hnd, hsymm, h0, hnot2, hnot_rac⟩

end KrishnapurSarkarAnticoncentration
