/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegPhysAuxBasic
public import NavierStokes.Unforced.Uniqueness.RegPhysAuxPressurePart2
public import NavierStokes.Unforced.Uniqueness.RegPhysAuxPressurePart3
public import PDE.Analysis.Complex.Definitions

/-!
# The pressure symbol along a solution is smooth in time in the weighted `L¹` spaces

For the pressure to be smooth in `(t, x)`, its symbol along a solution must be a smooth curve in the
weighted spaces `L¹((1 + |ξ|)ᵏ dξ)`. `Breakdown.SmoothFlow.contDiffOn_toWeightL1_pressureSingle`
proves `n` continuous derivatives, for all `k` and `n`, along a curve `F` that is continuous in
every `Hᵐ` on `[0, T]`, `T > 0`, satisfies the Duhamel formula and is solenoidal at each time. The
scalar symbol is carried as a vector symbol with one nonzero component.
`NavierStokes.Unforced.Uniqueness.RegPhysAux` uses it, and nine modules use
`Breakdown.SmoothFlow.memLp_pressureSymbol_single`, the integrability of that symbol.

## Motivation

The pressure of the classical solution is the inverse Fourier transform of the pressure symbol. To
make it smooth in `(t, x)`, the pressure symbol must be a smooth curve in the weighted `L¹`
spaces. This module proves it. It serves the regularity step of the chain from a profile to the
breakdown on `ℝ³` (question `unforced`).

## The idea

For a solenoidal symbol `f` the pressure symbol equals, for almost every `ξ`, the bilinear
expression `-∫ |ξ|⁻² (ξ · f(η)) (ξ · f(ξ - η)) dη`, which has no singularity at `ξ = 0` in its
bound: it is at most `9 (|f| ∗ |f|)(ξ)`. This expression is a continuous bilinear map on
`L¹((1 + |ξ|)ᵏ dξ)`. A continuous bilinear map of a smooth curve with itself is a smooth curve.
The scalar pressure symbol is carried as a vector symbol with one nonzero component, so that
the same spaces of vector symbols can be used.

## Main results

* **all** `Breakdown.SmoothFlow.memLp_pressureSymbol_single`: if a solenoidal symbol `f` is
  integrable for every weight `(1 + |ξ|)ᵏ`, then the pressure symbol of `f` times the first
  basis vector is integrable for every weight.
* **all** `Breakdown.SmoothFlow.contDiffOn_toWeightL1_pressureSingle`: for `T > 0` and a curve
  `F` that is continuous in every `Hᵐ` on `[0, T]`, satisfies the Duhamel formula and is
  solenoidal, the curve of the classes of the pressure symbol of `F(τ)` times the first basis
  vector is `n` times continuously differentiable on `[0, T]` in `L¹((1 + |ξ|)ᵏ dξ)`, for all
  `k` and `n`.

## Relations

Uses `Breakdown.SmoothFlow.exists_bilin_pressureSingle` of
`NavierStokes.Unforced.Uniqueness.RegPhysAuxPressurePart2`,
`Breakdown.SmoothFlow.PressureSingle.Internal.pressureSymbol_ae_eq` of
`NavierStokes.Unforced.Uniqueness.RegPhysAuxPressurePart3` and
`Breakdown.SmoothFlow.contDiffOn_toWeightL1` of `NavierStokes.Unforced.Uniqueness.RegCurve`. Used
by `NavierStokes.Unforced.Uniqueness.RegPhysAux`, and by
`NavierStokes.Unforced.CertTorus.PressureGradL2OfWiener`,
`NavierStokes.Unforced.Frac.RegPowerPressure` and `NavierStokes.Unforced.FracCert.WeakRegular`.

## What stays open

Nothing beyond the hypotheses on the curve.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

/-- If a solenoidal symbol `f` is integrable for every weight `(1 + |ξ|)ᵏ`, so is its pressure
symbol times the first basis vector. That is, `ξ ↦ pressureSymbol f ξ • e₀` is in `L¹` of
`weightL1Measure k` for every `k`, with `e₀` the first basis vector of `ℂ³`. -/
theorem memLp_pressureSymbol_single {f : Space → Coef} (hf : ∀ k, MemLp f 1 (weightL1Measure k))
    (hsol : IsSolenoidalSymbol f) (k : ℕ) :
    MemLp (fun ξ => pressureSymbol f ξ • EuclideanSpace.single (0 : Fin 3) (1 : ℂ)) 1
      (weightL1Measure k) := by
  show MemLp _ 1 (weightedVolume k)
  refine MemLp.ae_eq ?_ (PressureSingle.Internal.memLp_pressureSingle (hf k) (hf k))
  refine (weighted_ac k).ae_le ?_
  filter_upwards [PressureSingle.Internal.pressureSymbol_ae_eq (hf 1) hsol] with ξ hξ
  rw [hξ]

/-- Along a solution `F` on the Fourier side, the pressure symbol is `n` times continuously
differentiable in time with values in `L¹((1 + |ξ|)ᵏ dξ)`. Here `T > 0` and `F` is a curve of
symbols that is continuous in every `Hᵐ` on `[0, T]`, satisfies the Duhamel formula
`IsVarConstSymbol F 0 T` and is solenoidal at each time of `[0, T]`. For all `k` and `n`, the curve
`τ ↦ toWeightL1 k (pressureSymbol (F τ) • e₀)`, with `e₀` the first basis vector of `ℂ³`, is of
class `Cⁿ` on `[0, T]`. -/
theorem contDiffOn_toWeightL1_pressureSingle {T : ℝ} (hT : 0 < T) {F : ℝ → Space → Coef}
    (hF : ∀ m, IsHsCurve m F 0 T) (hd : IsVarConstSymbol F 0 T)
    (hs : ∀ t ∈ Icc 0 T, IsSolenoidalSymbol (F t)) (k n : ℕ) :
    ContDiffOn ℝ n (fun τ => toWeightL1 k
      (fun ξ => pressureSymbol (F τ) ξ • EuclideanSpace.single (0 : Fin 3) (1 : ℂ))) (Icc 0 T) := by
  obtain ⟨B, hB⟩ := exists_bilin_pressureSingle k
  have hmem : ∀ t ∈ Icc 0 T, MemLp (F t) 1 (weightL1Measure k) := fun t ht =>
    memLp_weight_of_curve hF ht k
  have hc := contDiffOn_toWeightL1 hT hF hd hs k n
  refine ContDiffOn.congr (B.isBoundedBilinearMap.contDiff.comp_contDiffOn (hc.prodMk hc)) ?_
  intro t ht
  have hp : MemLp (fun ξ => pressureSymbol (F t) ξ • EuclideanSpace.single (0 : Fin 3) (1 : ℂ)) 1
      (weightL1Measure k) :=
    memLp_pressureSymbol_single (fun m => memLp_weight_of_curve hF ht m) (hs t ht) k
  obtain ⟨h, hh⟩ := hB (F t) (F t) (hmem t ht) (hmem t ht)
  have hh' : B ((hmem t ht).toLp (F t)) ((hmem t ht).toLp (F t)) = h.toLp _ := hh
  show toWeightL1 k _ = B (toWeightL1 k (F t)) (toWeightL1 k (F t))
  unfold toWeightL1
  rw [dite_eq_left hp, dite_eq_left (hmem t ht)]
  have hae : (fun ξ => pressureSymbol (F t) ξ • EuclideanSpace.single (0 : Fin 3) (1 : ℂ)) =ᵐ[weightL1Measure k]
      (fun ξ => pressureBilinSymbol (F t) (F t) ξ • EuclideanSpace.single (0 : Fin 3) (1 : ℂ)) := by
    refine (weighted_ac k).ae_le ?_
    filter_upwards [PressureSingle.Internal.pressureSymbol_ae_eq (memLp_weight_of_curve hF ht 1) (hs t ht)] with ξ hξ
    rw [hξ]
  exact (MemLp.toLp_congr hp h hae).trans hh'.symm

end Breakdown.SmoothFlow
