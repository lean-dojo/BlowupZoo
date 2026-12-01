/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegAprioriAuxEnergyPart2
public import NavierStokes.Unforced.Uniqueness.RegAprioriAuxEnergyPart3
public import NavierStokes.Unforced.Uniqueness.RegPersistAuxMeas
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.ENNReal.Basic

/-!
# The time integral of the `Ḣ²` norm is bounded when the `Ḣ¹` norm is bounded

On the Fourier side, the energy inequality at the level of `Ḣ¹` bounds the dissipation
`∫ ‖F(s)‖²_{Ḣ²} ds` of a solution while its `Ḣ¹` norm stays bounded. The main result is
`Breakdown.SmoothFlow.lintegral_homNormSq_two_le`: for `m ≥ 3` and real `M`, `T` there is `K` such
that `‖F(t)‖²_{Ḣ¹} ≤ M` on `[0, T']` with `T' ≤ T` gives `∫₀^{T'} ‖F(s)‖²_{Ḣ²} ds ≤ K`.
`Breakdown.SmoothFlow.hsNormSq_apriori` uses `K` to control the weight in its integral inequality.

## Motivation

How much dissipation does a solution have while its `Ḣ¹` norm stays below a bound `M`? The answer
controls the weight in the integral inequality behind the a priori bound of the regularity step,
which the chain from a profile to the breakdown on `ℝ³` uses (question `unforced`).

## The idea

This is the energy inequality at the level of `Ḣ¹`, on the Fourier side. At each frequency the
Duhamel formula gives
`8π² ∫₀ᵀ |ξ|⁴ |F(s, ξ)|² ds ≤ |ξ|² |F(0, ξ)|² + 2 ∫₀ᵀ |ξ|² |F(s, ξ)| |N(F(s))(ξ)| ds`, where
`N` is the nonlinear term. After integration in `ξ` the nonlinear term is at most
`C ‖F‖^{3/2}_{Ḣ¹} ‖F‖^{3/2}_{Ḣ²}`. This is `a y^{3/4}` with `y = ‖F(s)‖²_{Ḣ²}`, and Young's
inequality `a y^{3/4} ≤ 4π² y + a (a / 4π²)³` absorbs it into the left side.

## Main results

* **all** `Breakdown.SmoothFlow.lintegral_homNormSq_two_le`: for `m ≥ 3` and real `M`, `T` there
  is `K` such that for every `T'` in `[0, T]` and every curve `F` that is continuous in `Hᵐ` on
  `[0, T']`, satisfies the Duhamel formula, is solenoidal at each time and has
  `‖F(t)‖²_{Ḣ¹} ≤ M` on `[0, T']`, one has `∫₀^{T'} ‖F(s)‖²_{Ḣ²} ds ≤ K`.

## Relations

Uses `Breakdown.SmoothFlow.energy_inequality_apply`,
`Breakdown.SmoothFlow.lintegral_weight_mul_nonlinSymbol_le`,
`PDE.Analysis.ofReal_mul_rpow_three_quarters_le` and the measurability statement
`Breakdown.SmoothFlow.aemeasurable_enorm_apply_of_varConst`. Used by
`Breakdown.SmoothFlow.hsNormSq_apriori` in `NavierStokes.Unforced.Uniqueness.RegApriori`.

## What stays open

The bound `M` of the `Ḣ¹` norm is a hypothesis. The constant `K` depends on `m`, `M` and `T`.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

/-- While the `Ḣ¹` norm stays bounded, the time integral of the squared `Ḣ²` norm is bounded. In
full: for `m ≥ 3` and real `M`, `T` there is `K` such that for every `T'` in `[0, T]` and every
curve `F` that is continuous in `Hᵐ` on `[0, T']`, satisfies the Duhamel formula, is solenoidal at
each time and has `‖F(t)‖²_{Ḣ¹} ≤ M` on `[0, T']`, one has `∫₀^{T'} ‖F(s)‖²_{Ḣ²} ds ≤ K`. The proof
integrates `Breakdown.SmoothFlow.energy_inequality_apply` over the frequencies, bounds the nonlinear
term by `C ‖F‖^{3/2}_{Ḣ¹} ‖F‖^{3/2}_{Ḣ²}` with
`Breakdown.SmoothFlow.lintegral_weight_mul_nonlinSymbol_le`, and absorbs it into the left side by
the Young inequality `PDE.Analysis.ofReal_mul_rpow_three_quarters_le`. -/
theorem lintegral_homNormSq_two_le (m : ℕ) (hm : 3 ≤ m) (M T : ℝ) : ∃ K : ℝ, ∀ T' ∈ Icc 0 T,
    ∀ F : ℝ → Space → Coef, IsHsCurve m F 0 T' → IsVarConstSymbol F 0 T' →
      (∀ t ∈ Icc 0 T', IsSolenoidalSymbol (F t)) →
      (∀ t ∈ Icc 0 T', homNormSq 1 (F t) ≤ ENNReal.ofReal M) →
      ∫⁻ s in Icc 0 T', homNormSq 2 (F s) ≤ ENNReal.ofReal K := by
  -- Take `C` from `lintegral_weight_mul_nonlinSymbol_le`. The constant of the statement is
  -- `max M 0` plus `T` times the number in `hc`, over `4 * π ^ 2`.
  obtain ⟨C, hC⟩ := lintegral_weight_mul_nonlinSymbol_le
  have ha : 0 ≤ 2 * max C 0 * max M 0 ^ (3 / 4 : ℝ) := by positivity
  have hc : 0 ≤ (2 * max C 0 * max M 0 ^ (3 / 4 : ℝ)) *
      ((2 * max C 0 * max M 0 ^ (3 / 4 : ℝ)) / (4 * π ^ 2)) ^ 3 := by positivity
  refine ⟨(max M 0 + (2 * max C 0 * max M 0 ^ (3 / 4 : ℝ)) *
      ((2 * max C 0 * max M 0 ^ (3 / 4 : ℝ)) / (4 * π ^ 2)) ^ 3 * T) / (4 * π ^ 2), ?_⟩
  intro T' hT' F hF hd hs hM
  -- If `T'` is zero, the measure restricted to `Icc 0 T'` is zero and so is the integral. From here
  -- `T'` is positive.
  rcases eq_or_lt_of_le hT'.1 with h0 | hpos
  · have hz : volume.restrict (Icc (0 : ℝ) T') = 0 := by
      rw [← h0, Icc_self]; exact Measure.restrict_eq_zero.2 Real.volume_singleton
    rw [hz, lintegral_zero_measure]; exact bot_le
  have hT0 : (0 : ℝ) ∈ Icc 0 T' := ⟨le_rfl, hpos.le⟩
  have h1 : IsHsCurve 1 F 0 T' := isHsCurve_of_le (by omega) hF
  have h3 : IsHsCurve 3 F 0 T' := isHsCurve_of_le hm hF
  have hFm := aemeasurable_enorm_apply_of_varConst hpos h1 hd
  have hNm := aemeasurable_enorm_nonlinSymbol h3 hs
  have hw : AEMeasurable (fun p : ℝ × Space => ENNReal.ofReal (‖p.2‖ ^ (2 * 2)))
      ((volume.restrict (Icc 0 T')).prod volume) :=
    (continuous_snd.norm.pow _).measurable.ennreal_ofReal.aemeasurable
  have hw' : AEMeasurable (fun p : ℝ × Space => ENNReal.ofReal (‖p.2‖ ^ (2 * 1)))
      ((volume.restrict (Icc 0 T')).prod volume) :=
    (continuous_snd.norm.pow _).measurable.ennreal_ofReal.aemeasurable
  -- Tonelli: the time integral of `homNormSq 2 (F s)` is an integral over `ξ` of time integrals
  -- (`hI`). The same swap for the nonlinear part is `hJ`.
  have hI : (∫⁻ s in Icc 0 T', homNormSq 2 (F s)) =
      ∫⁻ ξ, ∫⁻ s in Icc 0 T', ENNReal.ofReal (‖ξ‖ ^ (2 * 2)) * ‖F s ξ‖ₑ ^ 2 := by
    unfold homNormSq
    exact lintegral_lintegral_swap (f := fun s ξ => ENNReal.ofReal (‖ξ‖ ^ (2 * 2)) * ‖F s ξ‖ₑ ^ 2)
      (hw.mul (hFm.pow_const 2))
  have hJ : ∫⁻ ξ, ∫⁻ s in Icc 0 T', ENNReal.ofReal (‖ξ‖ ^ (2 * 1)) *
        (‖F s ξ‖ₑ * ‖nonlinSymbol (F s) ξ‖ₑ) =
      ∫⁻ s in Icc 0 T', ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ (2 * 1)) *
        (‖F s ξ‖ₑ * ‖nonlinSymbol (F s) ξ‖ₑ) :=
    (lintegral_lintegral_swap (f := fun s ξ => ENNReal.ofReal (‖ξ‖ ^ (2 * 1)) *
        (‖F s ξ‖ₑ * ‖nonlinSymbol (F s) ξ‖ₑ)) (hw'.mul (hFm.mul hNm))).symm
  have hm0 : AEMeasurable (fun ξ : Space => ENNReal.ofReal (‖ξ‖ ^ (2 * 1)) * ‖F 0 ξ‖ₑ ^ 2) volume :=
    (continuous_norm.pow _).measurable.ennreal_ofReal.aemeasurable.mul
      ((hF.1 0 hT0).1.eNorm.pow_const 2)
  -- Integrated over `ξ`, `energy_inequality_apply` bounds `8 * π ^ 2` times the integral by
  -- `homNormSq 1 (F 0)` plus the nonlinear part (`hstep`).
  have hstep : ENNReal.ofReal (8 * π ^ 2) * (∫⁻ s in Icc 0 T', homNormSq 2 (F s)) ≤
      homNormSq 1 (F 0) + ∫⁻ s in Icc 0 T', 2 * ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ (2 * 1)) *
        (‖F s ξ‖ₑ * ‖nonlinSymbol (F s) ξ‖ₑ) := by
    rw [hI, lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), ← hJ,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), homNormSq,
      ← lintegral_add_left' hm0]
    exact lintegral_mono fun ξ => energy_inequality_apply hpos h1 hd ξ
  -- By `hC`, the hypothesis `hM` and Young's inequality, the nonlinear part at time `s` is at most
  -- `4 * π ^ 2` times `homNormSq 2 (F s)` plus a constant.
  have hpt : ∀ s ∈ Icc 0 T', 2 * ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ (2 * 1)) *
        (‖F s ξ‖ₑ * ‖nonlinSymbol (F s) ξ‖ₑ) ≤
      ENNReal.ofReal (4 * π ^ 2) * homNormSq 2 (F s) +
        ENNReal.ofReal ((2 * max C 0 * max M 0 ^ (3 / 4 : ℝ)) *
          ((2 * max C 0 * max M 0 ^ (3 / 4 : ℝ)) / (4 * π ^ 2)) ^ 3) := by
    intro s hs'
    have hfs := hF.1 s hs'
    have h3s : hsNormSq 3 (F s) < ⊤ := lt_of_le_of_lt (hsNormSq_le_of_le hm _) hfs.2
    calc 2 * ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ (2 * 1)) * (‖F s ξ‖ₑ * ‖nonlinSymbol (F s) ξ‖ₑ)
        ≤ 2 * (ENNReal.ofReal C * homNormSq 1 (F s) ^ (3 / 4 : ℝ) *
            homNormSq 2 (F s) ^ (3 / 4 : ℝ)) := by
          gcongr; exact hC _ hfs.1 (hs s hs') h3s
      _ ≤ 2 * (ENNReal.ofReal (max C 0) * ENNReal.ofReal (max M 0) ^ (3 / 4 : ℝ) *
            homNormSq 2 (F s) ^ (3 / 4 : ℝ)) := by
          gcongr
          · exact le_max_left _ _
          · exact (hM s hs').trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
      _ = ENNReal.ofReal (2 * max C 0 * max M 0 ^ (3 / 4 : ℝ)) *
            homNormSq 2 (F s) ^ (3 / 4 : ℝ) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (le_max_right _ _) (by norm_num),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]
          simp only [ENNReal.ofReal_ofNat]
          ring
      _ ≤ _ := ofReal_mul_rpow_three_quarters_le ha _
  have hfin := setLIntegral_homNormSq_two_lt_top (by omega) hF
  have hint : ∫⁻ s in Icc 0 T', (ENNReal.ofReal (4 * π ^ 2) * homNormSq 2 (F s) +
        ENNReal.ofReal ((2 * max C 0 * max M 0 ^ (3 / 4 : ℝ)) *
          ((2 * max C 0 * max M 0 ^ (3 / 4 : ℝ)) / (4 * π ^ 2)) ^ 3)) =
      ENNReal.ofReal (4 * π ^ 2) * (∫⁻ s in Icc 0 T', homNormSq 2 (F s)) +
        ENNReal.ofReal ((2 * max C 0 * max M 0 ^ (3 / 4 : ℝ)) *
          ((2 * max C 0 * max M 0 ^ (3 / 4 : ℝ)) / (4 * π ^ 2)) ^ 3) * ENNReal.ofReal T' := by
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      setLIntegral_const, Real.volume_Icc, sub_zero]
  -- Integrated in time (`hmain`): `8 * π ^ 2` times the integral is at most `max M 0` plus
  -- `4 * π ^ 2` times the integral plus a constant times `T'`.
  have hmain : ENNReal.ofReal (8 * π ^ 2) * (∫⁻ s in Icc 0 T', homNormSq 2 (F s)) ≤
      ENNReal.ofReal (max M 0) + (ENNReal.ofReal (4 * π ^ 2) * (∫⁻ s in Icc 0 T', homNormSq 2 (F s)) +
        ENNReal.ofReal ((2 * max C 0 * max M 0 ^ (3 / 4 : ℝ)) *
          ((2 * max C 0 * max M 0 ^ (3 / 4 : ℝ)) / (4 * π ^ 2)) ^ 3) * ENNReal.ofReal T') := by
    refine hstep.trans ?_
    rw [← hint]
    exact add_le_add ((hM 0 hT0).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
      (setLIntegral_mono' measurableSet_Icc hpt)
  -- The integral is finite (`hfin`), so `4 * π ^ 2` times it cancels on both sides (`hXle`).
  have hX : ENNReal.ofReal (4 * π ^ 2) * (∫⁻ s in Icc 0 T', homNormSq 2 (F s)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne
  have h8 : ENNReal.ofReal (8 * π ^ 2) * (∫⁻ s in Icc 0 T', homNormSq 2 (F s)) =
      ENNReal.ofReal (4 * π ^ 2) * (∫⁻ s in Icc 0 T', homNormSq 2 (F s)) +
        ENNReal.ofReal (4 * π ^ 2) * (∫⁻ s in Icc 0 T', homNormSq 2 (F s)) := by
    rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 2; ring
  have hXle : ENNReal.ofReal (4 * π ^ 2) * (∫⁻ s in Icc 0 T', homNormSq 2 (F s)) ≤
      ENNReal.ofReal (max M 0) + ENNReal.ofReal ((2 * max C 0 * max M 0 ^ (3 / 4 : ℝ)) *
          ((2 * max C 0 * max M 0 ^ (3 / 4 : ℝ)) / (4 * π ^ 2)) ^ 3) * ENNReal.ofReal T' := by
    refine (ENNReal.add_le_add_iff_right hX).1 ?_
    calc _ = _ := h8.symm
      _ ≤ _ := hmain
      _ = _ := by ring
  -- Division by `4 * π ^ 2` and the bound of `T'` by `T` give the statement.
  have hpi : 0 < 4 * π ^ 2 := by positivity
  rw [ENNReal.ofReal_div_of_pos hpi, ENNReal.le_div_iff_mul_le
    (Or.inl (ENNReal.ofReal_pos.2 hpi).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  refine hXle.trans ?_
  rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_add (le_max_right _ _) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  gcongr
  exact hT'.2

end Breakdown.SmoothFlow
