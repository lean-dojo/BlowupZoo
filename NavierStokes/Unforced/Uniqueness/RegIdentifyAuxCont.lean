/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegEmbed
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.ENNReal.Basic

/-!
# The embedded physical field depends continuously on time

## Motivation

A mild solution is a continuous curve in the Hilbert space `X`. This module proves that the
embedded physical field of a solution on the Fourier side is such a curve. It serves the
identification of the Fourier solution with the mild solution, in the regularity step of the chain
from a profile to the breakdown on `ℝ³` (question `unforced`).

## The idea

The embedded physical field of a symbol `f` is the function `2π |ξ| f(ξ)` in `L²`. For the
difference `d` of two symbols, `‖2π |ξ| d‖²_{L²} ≤ 4π² ‖d‖²_{H¹}`. Along a curve that is
continuous in `H¹` the right side tends to zero, so the embedded fields converge in `X`.

## Main results

* **all** `Breakdown.SmoothFlow.continuousOn_embedX_physField`: assume `FieldOpRealized`. For a
  curve `F` that is continuous in every `Hᵐ` on `[0, T]` and solenoidal at each time, the curve
  of the embedded physical fields of `F(t)` is continuous on `[0, T]` with values in `X`.
* **general lemma** `Breakdown.SmoothFlow.Internal.RegIdentifyCont.eLpNorm_gradWeight_le`: for a
  symbol `d` that is measurable up to a null set, `‖2π |ξ| d‖_{L²} ≤ (4π² ‖d‖²_{H¹})^{1/2}`.

## Relations

Uses `Breakdown.SmoothFlow.coe_embedX_physField` of `NavierStokes.Unforced.Uniqueness.RegEmbed`.
Used by `NavierStokes.Unforced.Uniqueness.RegIdentify` and by
`NavierStokes.Unforced.Frac.RegPowerIdentify`.

The module uses the shared lemma `PDE.Analysis.tendsto_mul_rpow_half_zero` of
`PDE.Analysis.ENNReal.Basic`.

## What stays open

`FieldOpRealized` is a hypothesis here; the folder `FreqTr` proves it.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

namespace Internal.RegIdentifyCont

/-- For a symbol `d` that is measurable up to a null set, `‖2π |ξ| d‖_{L²} ≤ (4π² ‖d‖²_{H¹})^{1/2}`.
-/
theorem eLpNorm_gradWeight_le (d : Space → Coef) (hd : AEStronglyMeasurable d volume) :
    eLpNorm (fun ξ => (((2 * π * ‖ξ‖ : ℝ)) : ℂ) • d ξ) 2 volume ≤
      (ENNReal.ofReal (4 * π ^ 2) * hsNormSq 1 d) ^ (1 / 2 : ℝ) := by
  have hm : AEStronglyMeasurable (fun ξ => (((2 * π * ‖ξ‖ : ℝ)) : ℂ) • d ξ) volume :=
    (by fun_prop : Continuous fun ξ : Space => (((2 * π * ‖ξ‖ : ℝ)) : ℂ)).aestronglyMeasurable.smul hd
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hm]
  simp only [ENNReal.toReal_ofNat]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  rw [hsNormSq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun η => ?_
  have hw : 0 ≤ hsWeight 1 η := by unfold hsWeight; positivity
  rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul hw,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.rpow_two, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h6 : hsWeight 1 η = 1 + ‖η‖ ^ 2 := by simp [hsWeight]
  rw [h6]
  have key : (2 * π * ‖η‖ * ‖d η‖) ^ 2 + 4 * π ^ 2 * ‖d η‖ ^ 2 =
      4 * π ^ 2 * ((1 + ‖η‖ ^ 2) * ‖d η‖ ^ 2) := by ring
  have hp : 0 ≤ 4 * π ^ 2 * ‖d η‖ ^ 2 := by positivity
  linarith

end Internal.RegIdentifyCont

open Internal.RegIdentifyCont

/-- If `FieldOpRealized` holds, the curve `t ↦ embedX (physField (F t))` is continuous on `[0, T]`
with values in `X`. Here `F` is continuous in every `Hᵐ` on `[0, T]` (`IsHsCurve m F 0 T` for all
`m`) and `F t` is a solenoidal symbol for each `t` in `[0, T]`. -/
theorem continuousOn_embedX_physField (hR : FieldOpRealized) {T : ℝ} {F : ℝ → Space → Coef}
    (hF : ∀ m, IsHsCurve m F 0 T) (hs : ∀ t ∈ Icc 0 T, IsSolenoidalSymbol (F t)) :
    ContinuousOn (fun t => embedX (physField (F t))) (Icc 0 T) := by
  intro t₀ ht₀
  have hmem : ∀ᶠ t in 𝓝[Icc 0 T] t₀, t ∈ Icc 0 T := self_mem_nhdsWithin
  rw [ContinuousWithinAt, tendsto_iff_edist_tendsto_0]
  have hlim := tendsto_mul_rpow_half_zero ((hF 1).2 t₀ ht₀) (ENNReal.ofReal (4 * π ^ 2)) ENNReal.ofReal_ne_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hmem] with t ht
  have e1 := coe_embedX_physField hR ((hF 0).1 t ht).1 (hs t ht) (fun m => ((hF m).1 t ht).2)
  have e0 := coe_embedX_physField hR ((hF 0).1 t₀ ht₀).1 (hs t₀ ht₀)
    (fun m => ((hF m).1 t₀ ht₀).2)
  change edist ((embedX (physField (F t)) : X) : L2C) ((embedX (physField (F t₀)) : X) : L2C) ≤ _
  rw [Lp.edist_def, eLpNorm_congr_ae (e1.sub e0)]
  refine le_of_eq_of_le ?_ (eLpNorm_gradWeight_le (F t - F t₀)
    (((hF 0).1 t ht).1.sub ((hF 0).1 t₀ ht₀).1))
  congr 1
  funext ξ
  simp [smul_sub]

end Breakdown.SmoothFlow
