/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.ScaledStatements
public import NavierStokes.Unforced.Transfer.StatementsLocal

/-!
# A dilated and time-rescaled mild solution is a mild solution

## Motivation

The framework has a scaling symmetry: if `u` solves the equations, so does
`s ↦ D μ (u (μ s))`. The transfer theorem uses it to move each step of the construction to a
fixed time interval. This module proves the symmetry for mild solutions in a
`ScaledMildFramework`. It serves the transfer theorem in the analogue with fractional
dissipation (question `unforced`).

## The idea

Apply `D μ` to the Duhamel formula of `u` at the time `μ t`. The linear term is
`D μ (G (μ t) (u 0)) = G t (D μ (u 0))`. In the integral substitute `r = μ s`; this gives the
factor `μ`, and `μ • D μ (K (μ (t - s)) x x) = K (t - s) (D μ x) (D μ x)`. The integral
exists for the new curve by the statement on integrals of the bilinear term along bounded
continuous curves. Continuity of the new curve is clear.

## Main results

* **all** `Breakdown.scaledScale_of`: `VarConstIntegralStatement` implies
  `ScaledScaleStatement`: for a scaled framework `F`, `μ > 0`, `T ≥ 0` and a mild solution `u`
  on `[0, μ T]`, the curve `s ↦ F.D μ (u (μ s))` is a mild solution on `[0, T]`.
* **all** `Breakdown.FracInternal.scaled_kernel_eq_of_framework`: for `μ > 0` and `s < t`,
  with `x = u (μ s)`, `μ • F.D μ (F.K (μ t - μ s) x x) = F.K (t - s) (F.D μ x) (F.D μ x)`.

## Relations

The propositions are defined in `NavierStokes.Unforced.Frac.ScaledStatements` and
`NavierStokes.Unforced.Transfer.StatementsLocal`. The theorem is closed in
`NavierStokes.Unforced.Frac.ScaledExports` as `Breakdown.scaledScale` and is a hypothesis of
`Breakdown.scaledGlue_of`.

## What stays open

Nothing beyond `Breakdown.VarConstIntegralStatement`, which the folder `Transfer` proves.
-/

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown

namespace FracInternal

theorem scaled_kernel_eq_of_framework {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {κ : ℝ} (F : ScaledMildFramework X κ) (u : ℝ → X) (μ t s : ℝ)
    (hμ : 0 < μ) (hs : s < t) :
    μ • F.D μ (F.K (μ * t - μ * s) (u (μ * s)) (u (μ * s))) =
      F.K (t - s) (F.D μ (u (μ * s))) (F.D μ (u (μ * s))) := by
  rw [← mul_sub]
  exact F.D_K μ (t - s) hμ (sub_pos.mpr hs) _ _

end FracInternal

theorem scaledScale_of (h1 : VarConstIntegralStatement) : ScaledScaleStatement := by
  intro X _ _ _ κ F u μ T hμ hT hu
  obtain ⟨hcont, hmild⟩ := hu
  have hmaps : MapsTo (fun s => μ * s) (Icc 0 T) (Icc 0 (μ * T)) := fun s hs =>
    ⟨mul_nonneg hμ.le hs.1, mul_le_mul_of_nonneg_left hs.2 hμ.le⟩
  have hvc : ContinuousOn (fun s => F.D μ (u (μ * s))) (Icc 0 T) :=
    (F.D μ).continuous.comp_continuousOn
      (hcont.comp (continuous_const.mul continuous_id).continuousOn hmaps)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hvc
  have hint := (h1 X F.toHeatBilinear (fun s => F.D μ (u (μ * s)))
    (fun s => F.D μ (u (μ * s))) 0 T M M hT hvc hvc hM hM).1
  refine ⟨hvc, fun t ht => ⟨hint t ht, ?_⟩⟩
  obtain ⟨hi, he⟩ := hmild (μ * t) (hmaps ht)
  have hsub := intervalIntegral.smul_integral_comp_mul_left
    (f := fun r => F.D μ (F.K (μ * t - r) (u r) (u r))) (a := 0) (b := t) μ
  rw [mul_zero] at hsub
  simp only [mul_zero, sub_zero]
  rw [he, map_add, sub_zero, ← (F.D μ).intervalIntegral_comp_comm hi, ← hsub,
    ← intervalIntegral.integral_smul]
  congr 1
  · exact DFunLike.congr_fun (F.D_G μ t hμ ht.1) (u 0)
  · refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(volume : Measure ℝ).ae_ne t] with s hst hs
    rw [Set.uIoc_of_le ht.1] at hs
    exact FracInternal.scaled_kernel_eq_of_framework F u μ t s hμ (lt_of_le_of_ne hs.2 hst)

end Breakdown
