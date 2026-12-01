/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StSpaceReg
public import NavierStokes.Unforced.Uniqueness.RegPhysAuxPressure
import PDE.Analysis.Complex.Definitions

/-!
# The pressure symbol is a smooth curve in the weighted `L¹` spaces

## Motivation

The pressure of the solution in physical space is the inverse Fourier transform of the
pressure symbol. Its smoothness in `(t, x)` follows from smoothness in time of the symbol in
every space `L¹((1 + |ξ|)^k dξ)`. This module proves the latter. It serves the regularity of
mild solutions on `ℝ³`, in the analogue with fractional dissipation (question `unforced`).

## The idea

The pressure symbol is a quadratic expression in the symbol `f`: the contraction of the
advection symbol with `ξ`, divided by `2πi |ξ|²`. On each weighted `L¹` space it is the
diagonal of a bounded bilinear map (a lemma of the folder `Uniqueness`), and a bounded
bilinear map is smooth. The curve `t ↦ F(t)` is `n` times continuously differentiable in
every weighted space by the weighted curve statement. The composition is `n` times
continuously differentiable.

## Main results

* **all** `Breakdown.SmoothFlow.powerPressureCurve_of`: for `α > 1`,
  `PowerWeightCurveStatement α` implies `PowerPressureCurveStatement α`: for a solenoidal
  curve `F` in all Sobolev classes on `[0, T]` with the Duhamel formula and all `k`, `n`, the
  curve of the pressure symbols `pressureSymbol (F τ)`, written as vector symbols along the
  first coordinate, is `n` times continuously differentiable on `[0, T]` in `L¹` with the
  weight `(1 + ‖ξ‖)^k`.

## Relations

The propositions are defined in `NavierStokes.Unforced.Frac.StSpaceReg`; the module uses
`NavierStokes.Unforced.Uniqueness.RegPhysAuxPressure`. The theorem is used in
`NavierStokes.Unforced.Frac.SpaceExports`, as a hypothesis of
`Breakdown.SmoothFlow.powerPhysCurve_of`.

## What stays open

Nothing beyond `Breakdown.SmoothFlow.PowerWeightCurveStatement`, which
`Breakdown.SmoothFlow.powerWeightCurve_of` proves.
-/

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

theorem powerPressureCurve_of (α : ℝ) (_hα : 1 < α) (h1 : PowerWeightCurveStatement α) :
    PowerPressureCurveStatement α := by
  intro T hT F hF hd hs k n
  obtain ⟨B, hB⟩ := exists_bilin_pressureSingle k
  have hmem : ∀ t ∈ Icc 0 T, MemLp (F t) 1 (weightL1Measure k) := fun t ht =>
    memLp_weight_of_curve hF ht k
  have hc := (h1 T hT F hF hd hs).2 k n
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
  have hae : (fun ξ => pressureSymbol (F t) ξ • EuclideanSpace.single (0 : Fin 3) (1 : ℂ))
      =ᵐ[weightL1Measure k]
      (fun ξ => pressureBilinSymbol (F t) (F t) ξ • EuclideanSpace.single (0 : Fin 3) (1 : ℂ)) := by
    refine (weighted_ac k).ae_le ?_
    filter_upwards [PressureSingle.Internal.pressureSymbol_ae_eq
      (memLp_weight_of_curve hF ht 1) (hs t ht)] with ξ hξ
    rw [hξ]
  exact (MemLp.toLp_congr hp h hae).trans hh'.symm

end Breakdown.SmoothFlow
