/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegIdentifyAux
public import PDE.Analysis.Complex.Definitions

/-!
# The physical field of a solution on the Fourier side is a mild solution

The embedded physical field of a solution `F` on the Fourier side is the function `2π |ξ| F(t, ξ)`
in `X`, and the mild equation for it is the Duhamel formula of `F` times `2π |ξ|`.
`Breakdown.SmoothFlow.isMildX_embedX_physField` shows: if five propositions of the Fourier
realization hold, then `t ↦ embedX (physField (F t))` is a mild solution in `X` on `[0, T]`.
`NavierStokes.Unforced.Uniqueness.RegGlue` uses it, with the uniqueness of mild solutions, to
identify this curve with a given mild solution.

## Motivation

The regularity step builds a smooth solution on the Fourier side and must show that it is the mild
solution it started from. The first half is this module: the embedded physical field of the
Fourier solution is itself a mild solution in the space `X`. Uniqueness of mild solutions then
identifies the two. This serves the chain from a profile to the breakdown on `ℝ³`
(question `unforced`).

## The idea

Let `F` be a curve of symbols that is continuous in every `Hᵐ`, satisfies the Duhamel formula
and is solenoidal. The embedded physical field of `F(t)` is the function `2π |ξ| F(t, ξ)` in
`X`. The heat semigroup of `X` multiplies by `e^{-4π² t |ξ|²}`, and the bilinear term of `X`
at the embedded field is `2π |ξ| e^{-4π² τ |ξ|²} N(F)(ξ)`, with `N` the nonlinear term. So the
mild equation in `X` is the Duhamel formula multiplied by `2π |ξ|`, read for almost every `ξ`.

## Main results

* **all** `Breakdown.SmoothFlow.isMildX_embedX_physField`: assume the propositions
  `HeatSemigroup`, `FieldOpRealized`, `H1Consistency`, `BilinH1Formula` and `BilinExists` of the
  Fourier realization. For `T > 0` and a curve `F` that is continuous in every `Hᵐ` on `[0, T]`,
  satisfies the Duhamel formula and is solenoidal at each time, the curve of the embedded
  physical fields of `F(t)` is a mild solution in `X` on `[0, T]`: it is continuous, the
  bilinear term is integrable in time, and the mild equation holds.

## Relations

Uses `Breakdown.SmoothFlow.continuousOn_embedX_physField`,
`Breakdown.SmoothFlow.intervalIntegrable_bilinX_physField`,
`Breakdown.SmoothFlow.coe_integral_bilinX_physField`, `Breakdown.SmoothFlow.coe_heatX_ae` and
`Breakdown.SmoothFlow.coe_embedX_physField`. Used by `Breakdown.SmoothFlow.mildRegular_of_freq` in
`NavierStokes.Unforced.Uniqueness.RegGlue`.

## What stays open

The five propositions on the Fourier realization are hypotheses here; the folder `FreqTr`
proves them.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

/-- The embedded physical fields of a solution on the Fourier side form a mild solution in `X`. If
`HeatSemigroup`, `FieldOpRealized`, `H1Consistency`, `BilinH1Formula` and `BilinExists` hold,
`T > 0`, and `F` is continuous in every `Hᵐ` on `[0, T]`, satisfies the Duhamel formula and is
solenoidal at each time, then `IsMildX (fun t => embedX (physField (F t))) 0 T`. The proof gets
continuity from `Breakdown.SmoothFlow.continuousOn_embedX_physField` and integrability from
`Breakdown.SmoothFlow.intervalIntegrable_bilinX_physField`, and checks the mild equation for almost
every `ξ`, where it is the Duhamel formula of `F` multiplied by `2π |ξ|`. -/
theorem isMildX_embedX_physField (hH : HeatSemigroup) (hR : FieldOpRealized)
    (_hH1 : H1Consistency) (hB : BilinH1Formula) (_hBE : BilinExists) {T : ℝ} (hT : 0 < T)
    {F : ℝ → Space → Coef} (hF : ∀ m, IsHsCurve m F 0 T) (hd : IsVarConstSymbol F 0 T)
    (hs : ∀ t ∈ Icc 0 T, IsSolenoidalSymbol (F t)) :
    IsMildX (fun t => embedX (physField (F t))) 0 T := by
  have hm : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (F t) volume := fun t ht => ((hF 0).1 t ht).1
  have hfin : ∀ t ∈ Icc 0 T, ∀ m, hsNormSq m (F t) < ⊤ := fun t ht m => ((hF m).1 t ht).2
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  refine ⟨continuousOn_embedX_physField hR hF hs, fun t ht =>
    ⟨intervalIntegrable_bilinX_physField hR hB hT hF hs ht, ?_⟩⟩
  simp only [sub_zero]
  apply Subtype.ext
  apply Lp.ext
  have e0 := coe_embedX_physField hR (hm 0 h0) (hs 0 h0) (hfin 0 h0)
  have et := coe_embedX_physField hR (hm t ht) (hs t ht) (hfin t ht)
  have eh := coe_heatX_ae hH hR t (embedX (physField (F 0)))
  have ei := coe_integral_bilinX_physField hH hR hB hT hF hd hs ht
  have ea := Lp.coeFn_add ((heatX t (embedX (physField (F 0))) : X) : L2C)
    (((∫ s in (0 : ℝ)..t,
        bilinX (t - s) (embedX (physField (F s))) (embedX (physField (F s)))) : X) : L2C)
  filter_upwards [e0, et, eh, ei, ea] with ξ h0' ht' hh' hi' ha'
  have ha2 : (((heatX t (embedX (physField (F 0))) +
      ∫ s in (0 : ℝ)..t, bilinX (t - s) (embedX (physField (F s))) (embedX (physField (F s))) : X) :
        L2C) : Space → Coef) ξ =
      (((heatX t (embedX (physField (F 0)))) : X) : Space → Coef) ξ +
      (((∫ s in (0 : ℝ)..t, bilinX (t - s) (embedX (physField (F s))) (embedX (physField (F s)))) :
        X) : Space → Coef) ξ := ha'
  refine ht'.trans (ha2.trans ?_).symm
  rw [hh', hi', h0']
  have hfac : ∀ s, ((phiFactor (t - s) ξ : ℝ) : ℂ) • nonlinSymbol (F s) ξ =
      (((2 * π * ‖ξ‖ : ℝ)) : ℂ) • (((heatSymbol (t - s) ξ : ℝ) : ℂ) • nonlinSymbol (F s) ξ) := by
    intro s
    rw [smul_smul]
    congr 1
    simp only [phiFactor, heatSymbol]
    push_cast
    ring
  simp_rw [hfac]
  rw [intervalIntegral.integral_smul, smul_smul]
  have hheat : heatFactor t ξ = heatSymbol (t - 0) ξ := by
    simp only [heatFactor, heatSymbol, sub_zero, max_eq_left ht.1]
  rw [hheat, mul_comm, ← smul_smul, ← smul_add, ← hd t ht ξ]

end Breakdown.SmoothFlow
