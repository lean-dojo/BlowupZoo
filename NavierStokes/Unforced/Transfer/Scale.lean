/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Transfer.StatementsFrame
public import NavierStokes.Unforced.Transfer.StatementsLocal

/-!
# Mild solutions are invariant under the scaling of the framework

## Motivation

Each step of the transfer argument is rescaled to a fixed interval. Does the rescaled curve
solve the same mild equation? (question `unforced`) The module proves it for an abstract
framework, for the gluing step of the transfer theorem.

## The idea

A framework has a dilation `D μ` with `D μ ∘ G (μ t) = G t ∘ D μ` and
`μ D μ (K (μ τ) (u, v)) = K τ (D μ u, D μ v)`. For a mild solution `u` on `[0, μ T]` put
`v(s) = D μ (u (μ s))`. Applying `D μ` to the Duhamel formula of `u` at the time `μ t` and
substituting `r = μ s` in the integral gives the Duhamel formula of `v` at the time `t`; the
factor `μ` from the substitution is the one in the rule for the kernel.

## Main results

* **all** `Breakdown.scale_of`: if `VarConstIntegralStatement` holds, then `ScaleStatement`
  holds: for every framework, every `μ > 0`, every `T ≥ 0` and every mild solution `u` on
  `[0, μ T]`, the curve `s ↦ D μ (u (μ s))` is a mild solution on `[0, T]`.

The module has one private lemma, the rule for the kernel at the rescaled times.

## Relations

The statement is defined in `NavierStokes.Unforced.Transfer.StatementsFrame`; the rules of
the dilation are fields of `Breakdown.MildFramework` in
`NavierStokes.Unforced.Base.Framework`. `NavierStokes.Unforced.Transfer.Exports` closes the
hypothesis in `Breakdown.scale`, which `Breakdown.glue_of` uses.

## What stays open

Nothing beyond the hypothesis, which is used only for the integrability of the kernel term
and which `NavierStokes.Unforced.Transfer.VarConstIntegral` proves.
-/

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown

private theorem scaled_kernel_eq {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (F : MildFramework X) (u : ℝ → X) (μ t s : ℝ) (hμ : 0 < μ) (hs : s < t) :
    μ • F.D μ (F.K (μ * t - μ * s) (u (μ * s)) (u (μ * s))) =
      F.K (t - s) (F.D μ (u (μ * s))) (F.D μ (u (μ * s))) := by
  rw [← mul_sub]
  exact F.D_K μ (t - s) hμ (sub_pos.mpr hs) _ _

/-- If `VarConstIntegralStatement` holds, then `ScaleStatement` holds. That is, for every framework
`F`, every `μ > 0`, every `T ≥ 0` and every mild solution `u` on `[0, μ * T]`, the curve
`s ↦ F.D μ (u (μ * s))` is a mild solution on `[0, T]`. `VarConstIntegralStatement` is the estimate
of the Duhamel integral of a frame `H` for continuous curves bounded by `M` and `N`: it exists, is
continuous in time and has norm at most `4 * H.CK * (t - a) ^ (1/4) * M * N` for `t - a ≤ 1`. -/
theorem scale_of (h1 : VarConstIntegralStatement) : ScaleStatement := by
  intro X _ _ _ F u μ T hμ hT hu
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
    exact scaled_kernel_eq F u μ t s hμ (lt_of_le_of_ne hs.2 hst)

end Breakdown
