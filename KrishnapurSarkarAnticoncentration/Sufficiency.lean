/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KrishnapurSarkarAnticoncentration.Defs
public import KrishnapurSarkarAnticoncentration.LCDLayercake
import KrishnapurSarkarAnticoncentration.BasicBounds
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic Shell Summation, Sqrt-Scale Absorption, and i.i.d. Space Transfer

Proves:
- `relAntiConc_of_zeroMean_finiteSecondMoment` (Sufficiency of Main Theorem /
  generalization of Sodin's Theorem 7 removing symmetry and sub-exponentiality).
- `relAntiConc_sqrtScale_absorbs_exp` (absorption of `exp(-c γ²)` into `O(1 / D_γ(a))`
  at `γ = K √n`, `K ≥ 1 / 2`, yielding Equation (1) of `arXiv:1612.09045v2`).
- `relAntiConc_iIndepFun_eq_pi` (exact pushforward transfer from any Lean `Type 0` probability
  space `(Ω : Type, ℙ)` with `iIndepFun X ℙ` to `Measure.pi (fun _ => μ)`).
-/

@[expose] public section

open scoped Real ENNReal MeasureTheory
open MeasureTheory ProbabilityTheory Set

namespace KrishnapurSarkarAnticoncentration

/-- Helper: if `x ≤ y + ENNReal.ofReal (C / (k + 1))` for all `k : ℕ`, then `x ≤ y`. -/
private lemma ennreal_le_of_le_add_div_succ {x y : ℝ≥0∞} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k : ℕ, x ≤ y + ENNReal.ofReal (C / ((k : ℝ) + 1))) :
    x ≤ y := by
  by_cases hy : y = ⊤
  · rw [hy]; exact le_top
  · by_cases hx : x = ⊤
    · exfalso
      have h0 := h 0
      rw [hx] at h0
      have hne : y + ENNReal.ofReal (C / (((0 : ℕ) : ℝ) + 1)) ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨hy, ENNReal.ofReal_ne_top⟩
      exact hne (top_unique h0)
    · rw [← ENNReal.ofReal_toReal hx, ← ENNReal.ofReal_toReal hy]
      refine ENNReal.ofReal_le_ofReal ?_
      by_contra hlt
      push Not at hlt
      have hgap : 0 < x.toReal - y.toReal := sub_pos.mpr hlt
      obtain ⟨k, hk⟩ := exists_nat_gt (C / (x.toReal - y.toReal))
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hdiv_lt : C / ((k : ℝ) + 1) < x.toReal - y.toReal := by
        rw [div_lt_iff₀ hk_pos]
        have h1 : C < (k : ℝ) * (x.toReal - y.toReal) := (div_lt_iff₀ hgap).mp hk
        nlinarith
      have hle_k := h k
      have htoReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hy, ENNReal.ofReal_ne_top⟩) hle_k
      rw [ENNReal.toReal_add hy ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (div_nonneg hC hk_pos.le)] at htoReal
      linarith

/-- Helper: geometric sum `∑' k : ℕ, ENNReal.ofReal (r ^ k) = ENNReal.ofReal ((1 - r)⁻¹)` for `0 ≤ r < 1`. -/
private lemma tsum_ofReal_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' k : ℕ, ENNReal.ofReal (r ^ k)) = ENNReal.ofReal ((1 - r)⁻¹) := by
  have htsum : (∑' k : ℕ, r ^ k) = (1 - r)⁻¹ := tsum_geometric_of_lt_one hr0 hr1
  have hsumm : Summable (fun k : ℕ => r ^ k) := summable_geometric_of_lt_one hr0 hr1
  rw [← htsum, ← ENNReal.ofReal_tsum_of_nonneg (fun k => pow_nonneg hr0 k) hsumm]

/-- Sufficiency of the exact moment characterization (strengthening Sodin's Theorem 7 of
`arXiv:1612.09045v2` by removing symmetry and sub-exponentiality):
if `μ` is nondegenerate with `E[X] = 0` and `E[X²] < ∞`, then `∃ C c, SatisfiesRelAntiConc μ C c`. -/
theorem relAntiConc_of_zeroMean_finiteSecondMoment (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hnd : IsNondegenerate μ) (h2 : HasFiniteSecondMoment μ) (h0 : HasZeroMean μ) :
    ∃ C c : ℝ, SatisfiesRelAntiConc μ C c := by
  obtain ⟨C₀, c, hC₀_pos, hc_pos, hB⟩ := smallBall_secondMoment_bound μ hnd h2 h0
  refine ⟨5 * C₀, c, by positivity, hc_pos, ?_⟩
  intro n hn a b ha γ hγ
  set μn : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => μ)
  set Dinv : ℝ≥0∞ := (essentialLCD γ a)⁻¹
  set Eterm : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-c * γ ^ 2))
  by_cases hb0 : euclidNormSq b = 0
  · -- Case `b = 0`: let `h = 1 / (k + 1) → 0+` in (B) with `v = a`
    have hbi0 : ∀ i : Fin n, b i = 0 := by
      intro i
      have hle : (b i) ^ 2 ≤ ∑ j : Fin n, (b j) ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (b j)) (Finset.mem_univ i)
      have hsq0 : (b i) ^ 2 = 0 := le_antisymm (hle.trans_eq hb0) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq0
    have hdot_b0 : ∀ x : Fin n → ℝ, dotProd b x = 0 := by
      intro x; unfold dotProd; simp [hbi0]
    have hle_k : ∀ k : ℕ,
        μn { x : Fin n → ℝ | |dotProd a x| ≤ |dotProd b x| } ≤
          ENNReal.ofReal (5 * C₀) * (Dinv + Eterm) +
            ENNReal.ofReal (C₀ / ((k : ℝ) + 1)) := by
      intro k
      set hk : ℝ := 1 / ((k : ℝ) + 1)
      have hhk_pos : 0 < hk := by positivity
      have hsub : { x : Fin n → ℝ | |dotProd a x| ≤ |dotProd b x| } ⊆
          { x : Fin n → ℝ | |dotProd a x| ≤ hk } := by
        intro x hx
        rw [mem_setOf_eq, hdot_b0 x, abs_zero] at hx
        exact hx.trans hhk_pos.le
      have h1 : μn { x : Fin n → ℝ | |dotProd a x| ≤ hk } ≤
          ∫⁻ x, ENNReal.ofReal (1 + (dotProd a x) ^ 2)
            ∂(μn.restrict { x : Fin n → ℝ | |dotProd a x| ≤ hk }) := by
        calc μn { x | |dotProd a x| ≤ hk }
            = ∫⁻ _ , (1 : ℝ≥0∞) ∂(μn.restrict { x | |dotProd a x| ≤ hk }) := by
                simp
          _ ≤ ∫⁻ x, ENNReal.ofReal (1 + (dotProd a x) ^ 2)
                ∂(μn.restrict { x | |dotProd a x| ≤ hk }) := by
                refine lintegral_mono fun x => ?_
                rw [← ENNReal.ofReal_one]
                exact ENNReal.ofReal_le_ofReal (by linarith [sq_nonneg (dotProd a x)])
      have hBk := hB n hn a a ha ha hk γ hhk_pos hγ
      calc μn { x | |dotProd a x| ≤ |dotProd b x| }
          ≤ μn { x | |dotProd a x| ≤ hk } := measure_mono hsub
        _ ≤ ENNReal.ofReal C₀ * (ENNReal.ofReal hk + Dinv + Eterm) := h1.trans hBk
        _ = ENNReal.ofReal C₀ * (Dinv + Eterm) + ENNReal.ofReal (C₀ / ((k : ℝ) + 1)) := by
            rw [mul_add, mul_add, ← ENNReal.ofReal_mul hC₀_pos.le,
              show C₀ * hk = C₀ / ((k : ℝ) + 1) by dsimp [hk]; ring,
              add_assoc, add_comm (ENNReal.ofReal (C₀ / ((k : ℝ) + 1))), ← mul_add]
        _ ≤ ENNReal.ofReal (5 * C₀) * (Dinv + Eterm) + ENNReal.ofReal (C₀ / ((k : ℝ) + 1)) := by
            refine add_le_add_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _) _
    have hfin := ennreal_le_of_le_add_div_succ hC₀_pos.le hle_k
    simpa [hb0] using hfin
  · -- Case `b ≠ 0`: set `ε = ‖b‖ > 0`, `v = b / ε`, and sum dyadic shells over `T = v · X`
    have hb_pos : 0 < euclidNormSq b :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hb0)
    set ε : ℝ := Real.sqrt (euclidNormSq b)
    have hε_pos : 0 < ε := Real.sqrt_pos.mpr hb_pos
    set v : Fin n → ℝ := fun i => b i / ε
    have hv : euclidNormSq v = 1 := by
      unfold euclidNormSq
      have h1 : ∑ i : Fin n, (b i / ε) ^ 2 = (∑ i : Fin n, (b i) ^ 2) / ε ^ 2 := by
        simp_rw [div_pow, ← Finset.sum_div]
      rw [h1, Real.sq_sqrt hb_pos.le]
      exact div_self hb_pos.ne'
    have hdot_b : ∀ x : Fin n → ℝ, dotProd b x = ε * dotProd v x := by
      intro x
      unfold dotProd
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [v]; field_simp [hε_pos.ne']
    -- Cover `{|a·x| ≤ |b·x|}` by `{|a·x| ≤ ε}` and dyadic shells `A_k = {2^k < |v·x| ≤ 2^(k+1) ∧ |a·x| ≤ 2^(k+1) ε}`
    let A : ℕ → Set (Fin n → ℝ) := fun k =>
      { x : Fin n → ℝ | (2 : ℝ) ^ k < |dotProd v x| ∧ |dotProd v x| ≤ (2 : ℝ) ^ (k + 1) ∧
        |dotProd a x| ≤ (2 : ℝ) ^ (k + 1) * ε }
    have hcover :
        { x : Fin n → ℝ | |dotProd a x| ≤ |dotProd b x| } ⊆
          { x : Fin n → ℝ | |dotProd a x| ≤ ε } ∪ ⋃ k : ℕ, A k := by
      intro x hx
      rw [mem_setOf_eq, hdot_b x, abs_mul, abs_of_pos hε_pos] at hx
      by_cases hT : |dotProd v x| ≤ 1
      · left
        exact hx.trans (by nlinarith)
      · right
        push Not at hT
        -- Pick the largest `k : ℕ` with `2^k < |dotProd v x|` (via `Nat.log 2 ⌊|dotProd v x|⌋`)
        have hex_k : ∃ k : ℕ, (2 : ℝ) ^ k < |dotProd v x| ∧ |dotProd v x| ≤ (2 : ℝ) ^ (k + 1) := by
          have hex_top : ∃ m : ℕ, |dotProd v x| ≤ (2 : ℝ) ^ m := by
            obtain ⟨m, hm⟩ := exists_nat_gt |dotProd v x|
            refine ⟨m, hm.le.trans ?_⟩
            exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
          classical
          set m := Nat.find hex_top
          have hm_spec : |dotProd v x| ≤ (2 : ℝ) ^ m := Nat.find_spec hex_top
          have hm_pos : 0 < m := by
            by_contra hm0
            have hm_eq0 : m = 0 := by omega
            rw [hm_eq0, pow_zero] at hm_spec
            linarith
          refine ⟨m - 1, ?_, ?_⟩
          · have hlt := Nat.find_min hex_top (show m - 1 < m by omega)
            push Not at hlt
            exact hlt
          · rwa [Nat.sub_add_cancel hm_pos]
        rcases hex_k with ⟨k, hk1, hk2⟩
        refine mem_iUnion.mpr ⟨k, hk1, hk2, ?_⟩
        exact hx.trans (by nlinarith)
    -- Bound term 0: `μn {|a·x| ≤ ε} ≤ C₀ (ε + D⁻¹ + Eterm)`
    have hterm0 :
        μn { x : Fin n → ℝ | |dotProd a x| ≤ ε } ≤
          ENNReal.ofReal C₀ * (ENNReal.ofReal ε + Dinv + Eterm) := by
      have h1 : μn { x : Fin n → ℝ | |dotProd a x| ≤ ε } ≤
          ∫⁻ x, ENNReal.ofReal (1 + (dotProd v x) ^ 2)
            ∂(μn.restrict { x : Fin n → ℝ | |dotProd a x| ≤ ε }) := by
        calc μn { x | |dotProd a x| ≤ ε }
            = ∫⁻ _, (1 : ℝ≥0∞) ∂(μn.restrict { x | |dotProd a x| ≤ ε }) := by simp
          _ ≤ ∫⁻ x, ENNReal.ofReal (1 + (dotProd v x) ^ 2)
                ∂(μn.restrict { x | |dotProd a x| ≤ ε }) := by
                refine lintegral_mono fun x => ?_
                rw [← ENNReal.ofReal_one]
                exact ENNReal.ofReal_le_ofReal (by linarith [sq_nonneg (dotProd v x)])
      exact h1.trans (hB n hn a v ha hv ε γ hε_pos hγ)
    -- Bound each shell `k`: `μn (A k) ≤ C₀ * (2 * (1/2)^k * ε + (1/4)^k * (D⁻¹ + Eterm))`
    have hshell : ∀ k : ℕ,
        μn (A k) ≤
          ENNReal.ofReal C₀ *
            (ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ k) * ENNReal.ofReal ε +
             ENNReal.ofReal ((1 / 4 : ℝ) ^ k) * (Dinv + Eterm)) := by
      intro k
      have h4k_pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
      have h4k_le :
          ENNReal.ofReal ((4 : ℝ) ^ k) * μn (A k) ≤
            ∫⁻ x, ENNReal.ofReal (1 + (dotProd v x) ^ 2)
              ∂(μn.restrict { x : Fin n → ℝ | |dotProd a x| ≤ (2 : ℝ) ^ (k + 1) * ε }) := by
        have hsub_k : A k ⊆ { x : Fin n → ℝ | |dotProd a x| ≤ (2 : ℝ) ^ (k + 1) * ε } :=
          fun _ hx => hx.2.2
        have hmeas_Ak : MeasurableSet (A k) := by
          have hc1 : Continuous (fun x : Fin n → ℝ => |dotProd v x|) := by
            unfold dotProd
            exact continuous_abs.comp (continuous_finsetSum Finset.univ fun i _ =>
              continuous_const.mul (continuous_apply i))
          have hc2 : Continuous (fun x : Fin n → ℝ => |dotProd a x|) := by
            unfold dotProd
            exact continuous_abs.comp (continuous_finsetSum Finset.univ fun i _ =>
              continuous_const.mul (continuous_apply i))
          exact (measurableSet_lt measurable_const hc1.measurable).inter
            ((measurableSet_le hc1.measurable measurable_const).inter
              (measurableSet_le hc2.measurable measurable_const))
        calc ENNReal.ofReal ((4 : ℝ) ^ k) * μn (A k)
            = ∫⁻ _ in A k, ENNReal.ofReal ((4 : ℝ) ^ k) ∂μn := by
                rw [setLIntegral_const]
          _ ≤ ∫⁻ x in A k, ENNReal.ofReal (1 + (dotProd v x) ^ 2) ∂μn := by
                refine lintegral_mono_ae ((ae_restrict_mem hmeas_Ak).mono fun x hx => ?_)
                refine ENNReal.ofReal_le_ofReal ?_
                have hsq : ((2 : ℝ) ^ k) ^ 2 ≤ (dotProd v x) ^ 2 := by
                  rw [← sq_abs (dotProd v x)]
                  exact pow_le_pow_left₀ (by positivity) hx.1.le 2
                have h4 : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
                  rw [← pow_mul, mul_comm, pow_mul]; norm_num
                linarith
          _ ≤ ∫⁻ x in { x : Fin n → ℝ | |dotProd a x| ≤ (2 : ℝ) ^ (k + 1) * ε },
                ENNReal.ofReal (1 + (dotProd v x) ^ 2) ∂μn :=
                lintegral_mono_set hsub_k
      have hBk := hB n hn a v ha hv ((2 : ℝ) ^ (k + 1) * ε) γ (by positivity) hγ
      have hmul_inv := mul_le_mul_right (h4k_le.trans hBk) (ENNReal.ofReal ((1 / 4 : ℝ) ^ k))
      have hcancel : ENNReal.ofReal ((1 / 4 : ℝ) ^ k) * ENNReal.ofReal ((4 : ℝ) ^ k) = 1 := by
        rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow, show (1 / 4 : ℝ) * 4 = 1 by norm_num,
          one_pow, ENNReal.ofReal_one]
      rw [← mul_assoc, hcancel, one_mul] at hmul_inv
      refine hmul_inv.trans_eq ?_
      rw [mul_left_comm, add_assoc (ENNReal.ofReal ((2 : ℝ) ^ (k + 1) * ε)),
        mul_add (ENNReal.ofReal ((1 / 4 : ℝ) ^ k))]
      congr 2
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hpow : (1 / 4 : ℝ) ^ k * (2 : ℝ) ^ (k + 1) = 2 * (1 / 2 : ℝ) ^ k := by
        rw [pow_succ, ← mul_assoc, ← mul_pow, show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num]; ring
      rw [← mul_assoc, hpow]
    -- Sum `term 0` + `∑' k, μn (A k)`
    have hsum_shells :
        (∑' k : ℕ, μn (A k)) ≤
          ENNReal.ofReal (4 * C₀) * (ENNReal.ofReal ε + Dinv + Eterm) := by
      calc (∑' k : ℕ, μn (A k))
          ≤ ∑' k : ℕ,
              ENNReal.ofReal C₀ *
                (ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ k) * ENNReal.ofReal ε +
                 ENNReal.ofReal ((1 / 4 : ℝ) ^ k) * (Dinv + Eterm)) :=
            ENNReal.tsum_le_tsum hshell
        _ = ENNReal.ofReal C₀ *
              ((∑' k : ℕ, ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ k)) * ENNReal.ofReal ε +
               (∑' k : ℕ, ENNReal.ofReal ((1 / 4 : ℝ) ^ k)) * (Dinv + Eterm)) := by
            rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_mul_right,
              ENNReal.tsum_mul_right]
        _ ≤ ENNReal.ofReal C₀ * (ENNReal.ofReal 4 * ENNReal.ofReal ε + ENNReal.ofReal 4 * (Dinv + Eterm)) := by
            refine mul_le_mul_right (add_le_add ?_ ?_) _
            · refine mul_le_mul_left ?_ _
              have h2 : (∑' k : ℕ, ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ k)) = ENNReal.ofReal 4 := by
                have hrew : (fun k : ℕ => ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ k)) =
                    fun k => ENNReal.ofReal 2 * ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
                  funext k; exact ENNReal.ofReal_mul (by norm_num)
                rw [hrew, ENNReal.tsum_mul_left, tsum_ofReal_pow (by norm_num) (by norm_num),
                  ← ENNReal.ofReal_mul (by norm_num)]
                congr 1; norm_num
              rw [h2]
            · refine mul_le_mul_left ?_ _
              rw [tsum_ofReal_pow (by norm_num) (by norm_num)]
              exact ENNReal.ofReal_le_ofReal (by norm_num)
        _ = ENNReal.ofReal (4 * C₀) * (ENNReal.ofReal ε + Dinv + Eterm) := by
            rw [← mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hC₀_pos.le, mul_comm C₀ 4, add_assoc]
    calc μn { x | |dotProd a x| ≤ |dotProd b x| }
        ≤ μn ({ x | |dotProd a x| ≤ ε } ∪ ⋃ k : ℕ, A k) := measure_mono hcover
      _ ≤ μn { x | |dotProd a x| ≤ ε } + μn (⋃ k : ℕ, A k) := measure_union_le _ _
      _ ≤ μn { x | |dotProd a x| ≤ ε } + ∑' k : ℕ, μn (A k) :=
          add_le_add le_rfl (measure_iUnion_le A)
      _ ≤ ENNReal.ofReal C₀ * (ENNReal.ofReal ε + Dinv + Eterm) +
            ENNReal.ofReal (4 * C₀) * (ENNReal.ofReal ε + Dinv + Eterm) :=
          add_le_add hterm0 hsum_shells
      _ = ENNReal.ofReal (5 * C₀) * (ENNReal.ofReal ε + Dinv + Eterm) := by
          rw [← add_mul, ← ENNReal.ofReal_add hC₀_pos.le (by positivity)]
          congr 2; ring

/-- At `γ = K √n` (`K ≥ 1 / 2`), rounding at `t = 5 √n` gives `D_γ(a) ≤ 5 √n`, absorbing
`exp(-c γ²)` into `O(1 / D_γ(a))` and establishing Equation (1) for every nondegenerate
centered law with finite second moment. -/
theorem relAntiConc_sqrtScale_absorbs_exp (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hnd : IsNondegenerate μ) (h2 : HasFiniteSecondMoment μ) (h0 : HasZeroMean μ)
    (K : ℝ) (hK : 1 / 2 ≤ K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (_ : 1 ≤ n) (a b : Fin n → ℝ) (_ : euclidNormSq a = 1),
        Measure.pi (fun _ : Fin n => μ)
          { x : Fin n → ℝ | |dotProd a x| ≤ |dotProd b x| } ≤
        ENNReal.ofReal C *
          (ENNReal.ofReal (Real.sqrt (euclidNormSq b)) +
           (essentialLCD (K * Real.sqrt (n : ℝ)) a)⁻¹) := by
  obtain ⟨C₁, c, hC₁, hc, hRAC⟩ := relAntiConc_of_zeroMean_finiteSecondMoment μ hnd h2 h0
  have hK_pos : 0 < K := by linarith
  set α : ℝ := 5 / (c * K ^ 2)
  have hα_pos : 0 < α := by positivity
  refine ⟨C₁ * (1 + α), by positivity, ?_⟩
  intro n hn a b ha
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hγ_pos : 0 < K * Real.sqrt (n : ℝ) := mul_pos hK_pos hsqn_pos
  -- Rounding at `t = 5 √n` proves `essentialLCD (K √n) a ≤ 5 √n`
  have hD_le : essentialLCD (K * Real.sqrt (n : ℝ)) a ≤ ENNReal.ofReal (5 * Real.sqrt (n : ℝ)) := by
    refine sInf_le ⟨5 * Real.sqrt (n : ℝ), ⟨by positivity, fun i => round (5 * Real.sqrt (n : ℝ) * a i), ?_, ?_⟩, rfl⟩
    · have hbd : euclidNormSq (fun i => 5 * Real.sqrt (n : ℝ) * a i -
          (round (5 * Real.sqrt (n : ℝ) * a i) : ℝ)) ≤ (n : ℝ) / 4 := by
        unfold euclidNormSq
        calc ∑ i : Fin n, (5 * Real.sqrt (n : ℝ) * a i - (round (5 * Real.sqrt (n : ℝ) * a i) : ℝ)) ^ 2
            ≤ ∑ _i : Fin n, (1 / 4 : ℝ) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have h := abs_sub_round (5 * Real.sqrt (n : ℝ) * a i)
              rw [← sq_abs]; nlinarith [abs_nonneg (5 * Real.sqrt (n : ℝ) * a i - (round (5 * Real.sqrt (n : ℝ) * a i) : ℝ))]
          _ = (n : ℝ) / 4 := by simp [div_eq_mul_inv]
      refine hbd.trans ?_
      rw [mul_pow, Real.sq_sqrt hn_pos.le]
      have hK2 : (1 / 4 : ℝ) ≤ K ^ 2 := by nlinarith
      nlinarith
    · have hbd : euclidNormSq (fun i => 5 * Real.sqrt (n : ℝ) * a i -
          (round (5 * Real.sqrt (n : ℝ) * a i) : ℝ)) ≤ (n : ℝ) / 4 := by
        unfold euclidNormSq
        calc ∑ i : Fin n, (5 * Real.sqrt (n : ℝ) * a i - (round (5 * Real.sqrt (n : ℝ) * a i) : ℝ)) ^ 2
            ≤ ∑ _i : Fin n, (1 / 4 : ℝ) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have h := abs_sub_round (5 * Real.sqrt (n : ℝ) * a i)
              rw [← sq_abs]; nlinarith [abs_nonneg (5 * Real.sqrt (n : ℝ) * a i - (round (5 * Real.sqrt (n : ℝ) * a i) : ℝ))]
          _ = (n : ℝ) / 4 := by simp [div_eq_mul_inv]
      rw [mul_pow, Real.sq_sqrt hn_pos.le]
      linarith
  have hexp_absorb :
      ENNReal.ofReal (Real.exp (-c * (K * Real.sqrt (n : ℝ)) ^ 2)) ≤
        ENNReal.ofReal α * (essentialLCD (K * Real.sqrt (n : ℝ)) a)⁻¹ := by
    have hinv_ge : ENNReal.ofReal ((5 * Real.sqrt (n : ℝ))⁻¹) ≤ (essentialLCD (K * Real.sqrt (n : ℝ)) a)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos (by positivity)]
      exact ENNReal.inv_le_inv.mpr hD_le
    have hreal : Real.exp (-c * (K * Real.sqrt (n : ℝ)) ^ 2) ≤ α * (5 * Real.sqrt (n : ℝ))⁻¹ := by
      have harg : c * (K * Real.sqrt (n : ℝ)) ^ 2 = c * K ^ 2 * (n : ℝ) := by
        rw [mul_pow, Real.sq_sqrt hn_pos.le]; ring
      have h1 : c * K ^ 2 * (n : ℝ) ≤ Real.exp (c * K ^ 2 * (n : ℝ)) := by
        have := Real.add_one_le_exp (c * K ^ 2 * (n : ℝ)); linarith
      have h2 : Real.exp (-c * (K * Real.sqrt (n : ℝ)) ^ 2) ≤ (c * K ^ 2 * (n : ℝ))⁻¹ := by
        rw [show -c * (K * Real.sqrt (n : ℝ)) ^ 2 = -(c * K ^ 2 * (n : ℝ)) by linarith,
          Real.exp_neg]
        exact inv_anti₀ (by positivity) h1
      have hsq_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hsq : Real.sqrt (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
          rw [Real.sq_sqrt hn_pos.le]; nlinarith
        nlinarith [Real.sqrt_nonneg (n : ℝ)]
      have h3 : (c * K ^ 2 * (n : ℝ))⁻¹ ≤ α * (5 * Real.sqrt (n : ℝ))⁻¹ := by
        have hEq : α * (5 * Real.sqrt (n : ℝ))⁻¹ = (c * K ^ 2 * Real.sqrt (n : ℝ))⁻¹ := by
          dsimp [α]; field_simp [hc.ne', hK_pos.ne', hsqn_pos.ne']
        rw [hEq]
        exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hsq_le (by positivity))
      exact h2.trans h3
    calc ENNReal.ofReal (Real.exp (-c * (K * Real.sqrt (n : ℝ)) ^ 2))
        ≤ ENNReal.ofReal (α * (5 * Real.sqrt (n : ℝ))⁻¹) := ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal α * ENNReal.ofReal ((5 * Real.sqrt (n : ℝ))⁻¹) := ENNReal.ofReal_mul hα_pos.le
      _ ≤ ENNReal.ofReal α * (essentialLCD (K * Real.sqrt (n : ℝ)) a)⁻¹ := mul_le_mul_right hinv_ge _
  have hmain := hRAC n hn a b ha (K * Real.sqrt (n : ℝ)) hγ_pos
  refine hmain.trans ?_
  have hadd_le :
      ENNReal.ofReal (Real.sqrt (euclidNormSq b)) + (essentialLCD (K * Real.sqrt (n : ℝ)) a)⁻¹ +
          ENNReal.ofReal (Real.exp (-c * (K * Real.sqrt (n : ℝ)) ^ 2)) ≤
        ENNReal.ofReal (1 + α) *
          (ENNReal.ofReal (Real.sqrt (euclidNormSq b)) + (essentialLCD (K * Real.sqrt (n : ℝ)) a)⁻¹) := by
    rw [ENNReal.ofReal_add zero_le_one hα_pos.le, ENNReal.ofReal_one, add_mul, one_mul, mul_add]
    exact add_le_add le_rfl (hexp_absorb.trans le_add_self)
  calc ENNReal.ofReal C₁ *
          (ENNReal.ofReal (Real.sqrt (euclidNormSq b)) + (essentialLCD (K * Real.sqrt (n : ℝ)) a)⁻¹ +
            ENNReal.ofReal (Real.exp (-c * (K * Real.sqrt (n : ℝ)) ^ 2)))
      ≤ ENNReal.ofReal C₁ *
          (ENNReal.ofReal (1 + α) *
            (ENNReal.ofReal (Real.sqrt (euclidNormSq b)) + (essentialLCD (K * Real.sqrt (n : ℝ)) a)⁻¹)) :=
        mul_le_mul_right hadd_le _
    _ = ENNReal.ofReal (C₁ * (1 + α)) *
          (ENNReal.ofReal (Real.sqrt (euclidNormSq b)) + (essentialLCD (K * Real.sqrt (n : ℝ)) a)⁻¹) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hC₁.le]

/-- Probability-space transfer: for any Lean `Type 0` probability space `(Ω : Type, ℙ)` (universe
fixed at `Type`, not universe-polymorphic) and i.i.d. `X : Fin n → Ω → ℝ` with common law `μ`,
the relative event probability equals the canonical `Measure.pi` probability. -/
theorem relAntiConc_iIndepFun_eq_pi {Ω : Type} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [IsProbabilityMeasure ℙ] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {n : ℕ} (X : Fin n → Ω → ℝ) (hmeas : ∀ i, AEMeasurable (X i) ℙ)
    (hind : iIndepFun X ℙ) (hlaw : ∀ i, ℙ.map (X i) = μ) (a b : Fin n → ℝ) :
    ℙ { ω : Ω | |∑ i : Fin n, a i * X i ω| ≤ |∑ i : Fin n, b i * X i ω| } =
      Measure.pi (fun _ : Fin n => μ)
        { x : Fin n → ℝ | |dotProd a x| ≤ |dotProd b x| } := by
  have hmap : ℙ.map (fun ω i => X i ω) = Measure.pi (fun _ : Fin n => μ) := by
    rw [hind.map_fun_eq_pi_map hmeas]
    congr 1; funext i; exact hlaw i
  have hset_meas : MeasurableSet { x : Fin n → ℝ | |dotProd a x| ≤ |dotProd b x| } := by
    have hc1 : Continuous (fun x : Fin n → ℝ => |dotProd a x|) := by
      unfold dotProd
      exact continuous_abs.comp (continuous_finsetSum Finset.univ fun i _ =>
        continuous_const.mul (continuous_apply i))
    have hc2 : Continuous (fun x : Fin n → ℝ => |dotProd b x|) := by
      unfold dotProd
      exact continuous_abs.comp (continuous_finsetSum Finset.univ fun i _ =>
        continuous_const.mul (continuous_apply i))
    exact measurableSet_le hc1.measurable hc2.measurable
  have hfun_meas : AEMeasurable (fun ω (i : Fin n) => X i ω) ℙ :=
    aemeasurable_pi_iff.mpr hmeas
  rw [← hmap, Measure.map_apply_of_aemeasurable hfun_meas hset_meas]
  rfl

end KrishnapurSarkarAnticoncentration
