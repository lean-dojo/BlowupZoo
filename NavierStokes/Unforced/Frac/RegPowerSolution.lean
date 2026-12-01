/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StSpaceReg
public import NavierStokes.Unforced.Uniqueness.RegPhysAuxProduct
public import PDE.Analysis.Complex.Definitions

/-!
# The field of a smooth solution on the Fourier side solves the fractional equations

## Motivation

This module is the end of the passage from the Fourier side to physical space: the field
and the pressure of a solution `F` in all Sobolev classes form a classical solution of the
fractional equations with unit viscosity on `[0, T]`. It serves the regularity of mild
solutions on `ℝ³`, in the analogue with fractional dissipation (question `unforced`).

## The idea

By the physical curve statement, `∂ₜu` is the field of the symbol `-(2π|ξ|)^{2α} F + N(F)`,
`(-Δ)^α u` is the field of `(2π|ξ|)^{2α} F`, the advection term is the field of
`advectionSymbol F`, and `∇p` is the field of `gradPressureSymbol F`. On symbols,
`N(f) + advectionSymbol f = -gradPressureSymbol f`: the nonlinear term is minus the
projection of the advection symbol, and the pressure gradient is the removed component. The
field of a sum of integrable symbols is the sum of the fields, so
`∂ₜu + (u·∇)u + (-Δ)^α u = -∇p`. The divergence of `u` vanishes because `F(t)` is orthogonal
to `ξ`.

## Main results

* **all** `Breakdown.SmoothFlow.powerSolutionOn_of`: `PowerPhysCurveStatement α` implies
  `PowerSolutionOnStatement α` (the hypothesis `α > 1` is not used): for `T > 0` and a
  solenoidal curve `F` in all Sobolev classes on `[0, T]` with the Duhamel formula,
  `FracSolutionOn α T (fun t => physField (F t)) (fun t => physScalar (pressureSymbol (F t)))`.

The 3 private declarations are the field of a negated symbol and the two identities between
symbols.

## Relations

The propositions are defined in `NavierStokes.Unforced.Frac.StSpaceReg` and
`Breakdown.FracSolutionOn` in `NavierStokes.Unforced.Frac.StSpace`. The module uses
`NavierStokes.Unforced.Uniqueness.RegPhysAuxProduct`. The theorem is used in
`NavierStokes.Unforced.Frac.SpaceExports`
(`Breakdown.FracInternal.SpaceAssembly.solutionOn`), as a hypothesis of
`Breakdown.fracMildRegular_of`.

## What stays open

Nothing beyond `Breakdown.SmoothFlow.PowerPhysCurveStatement`, which
`Breakdown.SmoothFlow.powerPhysCurve_of` proves.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

private theorem physField_neg_apply (g : Space → Coef) (x : Space) :
    physField (fun ξ => -g ξ) x = -physField g x := by
  simp only [physField, Real.fourierInv_eq, smul_neg, integral_neg, map_neg]

private theorem nonlin_add_advection (f : Space → Coef) (ξ : Space) :
    nonlinSymbol f ξ + advectionSymbol f ξ = -gradPressureSymbol f ξ := by
  have h := timeDerivSymbol_add_advectionSymbol f ξ
  simp only [timeDerivSymbol, sspSymbol] at h
  rw [add_assoc, sub_eq_add_neg] at h
  exact add_left_cancel h

private theorem powerTimeDeriv_add_advection_add_power (α : ℝ) (f : Space → Coef) (ξ : Space) :
    powerTimeDerivSymbol α f ξ + advectionSymbol f ξ + powerSymbol α f ξ =
      -gradPressureSymbol f ξ := by
  simp only [powerTimeDerivSymbol]
  rw [add_assoc (-powerSymbol α f ξ), nonlin_add_advection]
  abel

theorem powerSolutionOn_of (α : ℝ) (_hα : 1 < α) (h1 : PowerPhysCurveStatement α) :
    PowerSolutionOnStatement α := by
  intro T hT F hF hd hs
  obtain ⟨hsv, hsp, hder, hint, hpow, hgrad⟩ := h1 T hT F hF hd hs
  refine ⟨hsv, hsp, ?_, ?_⟩
  · intro t ht x
    have htc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    obtain ⟨i1, i2, i3, _⟩ := hint t htc
    rw [(hder t ht x).deriv, advectionAt_physField (fun k => memLp_weight_of_curve hF htc k) (hs t htc) x,
      hpow t htc x, hgrad t htc x, ← physField_add i1 i2, ← physField_add (f := fun ξ => powerTimeDerivSymbol α (F t) ξ + advectionSymbol (F t) ξ) (i1.add i2) i3,
      ← physField_neg_apply]
    congr 1
    funext ξ
    exact powerTimeDeriv_add_advection_add_power α (F t) ξ
  · intro t ht x
    exact divergenceAt_physField (memLp_weight_of_curve hF ht 1) (fun ξ => ((hs t ht) ξ).1) x

end Breakdown.SmoothFlow
