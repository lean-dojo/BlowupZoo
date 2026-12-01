/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegEmbed
public import NavierStokes.Unforced.Uniqueness.RegBounds
public import NavierStokes.Unforced.Uniqueness.RegIdentifyAuxAdvect
public import NavierStokes.Unforced.Uniqueness.RegIdentifyAuxSymbol
public import NavierStokes.Unforced.Uniqueness.RegIdentifyAuxDivFree
public import PDE.Analysis.Complex.Definitions

/-!
# The bilinear term of the mild framework at a physical field, on the Fourier side

At the embedded physical field of a symbol `f`, the abstract bilinear term of the mild framework on
`X` is the function `2π |ξ| e^{-4π² τ |ξ|²} N(f)(ξ)`, with `N` the nonlinear term.
`Breakdown.SmoothFlow.coe_bilinX_physField` proves it for almost every `ξ`, if `FieldOpRealized` and
`BilinH1Formula` hold, for every measurable solenoidal `f` with all `Hᵐ` norms finite and every
`τ > 0`. `NavierStokes.Unforced.Uniqueness.RegIdentifyAux` and
`NavierStokes.Unforced.Uniqueness.RegIdentifyAuxVecIntegral` use it.

## Motivation

The mild framework has an abstract bilinear term on the Hilbert space `X`. What is it at the
embedded physical field of a symbol? This module computes it. It serves the identification of the
Fourier solution with the mild solution, in the regularity step of the chain from a profile to the
breakdown on `ℝ³` (question `unforced`).

## The idea

For a smooth divergence-free field `u` in `H¹` with bounded `u` and `∇u`, the bilinear term at
the embedding of `u` is minus the heat flow at time `τ`, composed with the projection onto
divergence-free fields and the embedding, of `(u · ∇)u`. This is the proposition
`BilinH1Formula`. For the physical field of a symbol `f` the advection term is the physical
field of the advection symbol, and the heat flow with projection multiplies the symbol by
`2π |ξ| e^{-4π² τ |ξ|²} P(ξ)`. The result is `2π |ξ| e^{-4π² τ |ξ|²} N(f)(ξ)`.

## Main results

* **all** `Breakdown.SmoothFlow.coe_bilinX_physField`: assume `FieldOpRealized` and
  `BilinH1Formula`. For a measurable solenoidal symbol `f` with every `Hᵐ` norm finite and
  `τ > 0`, the bilinear term at time lag `τ` of the embedded physical field of `f` with itself
  equals `2π |ξ| e^{-4π² τ |ξ|²} N(f)(ξ)` for almost every `ξ`.

## Relations

Uses `Breakdown.SmoothFlow.isH1Field_physField`, `Breakdown.SmoothFlow.norm_physField_le`,
`Breakdown.SmoothFlow.norm_fderiv_physField_le`, `Breakdown.SmoothFlow.advectionAt_physField_eq`,
`Breakdown.SmoothFlow.memLp_one_advectionSymbol`, `Breakdown.SmoothFlow.advectionSymbol_neg` and
`Breakdown.SmoothFlow.coe_heatDivFree_physField`. Used by
`NavierStokes.Unforced.Uniqueness.RegIdentifyAux` and
`NavierStokes.Unforced.Uniqueness.RegIdentifyAuxVecIntegral`;
`NavierStokes.Unforced.Frac.RegPowerBilinPhys` imports the module.

## What stays open

`FieldOpRealized` and `BilinH1Formula` are hypotheses here; the folder `FreqTr` proves them.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq
/-- The bilinear term at the embedded physical field of `f` is `φ(τ, ξ) N(f)(ξ)` for almost every
`ξ`. Here `φ(τ, ξ) = 2π |ξ| e^{-4π² τ |ξ|²}` is `phiFactor`, `N` is `nonlinSymbol`, and the
hypotheses are `FieldOpRealized` and `BilinH1Formula`, a measurable solenoidal symbol `f` with every
`Hᵐ` norm finite, and `τ > 0`. The proof applies `BilinH1Formula` to `physField f`, which is in `H¹`
with bounded value and gradient, rewrites `(u · ∇)u` as the physical field of the advection symbol
with `Breakdown.SmoothFlow.advectionAt_physField_eq`, and reads the heat flow with projection on the
Fourier side with `Breakdown.SmoothFlow.coe_heatDivFree_physField`. -/
theorem coe_bilinX_physField (hR : FieldOpRealized) (hB : BilinH1Formula)
    {f : Space → Coef} (hm : AEStronglyMeasurable f volume) (hs : IsSolenoidalSymbol f)
    (hf : ∀ m, hsNormSq m f < ⊤) {τ : ℝ} (hτ : 0 < τ) :
    ((bilinX τ (embedX (physField f)) (embedX (physField f)) : X) : Space → Coef) =ᵐ[volume]
      fun ξ => ((phiFactor τ ξ : ℝ) : ℂ) • nonlinSymbol f ξ := by
  have hH1f := isH1Field_physField hm hs hf
  have hbd : ∃ C, ∀ x, ‖physField f x‖ ≤ C ∧ ‖fderiv ℝ (physField f) x‖ ≤ C :=
    ⟨max (freqL1Norm f).toReal (2 * π * (gradFreqL1Norm f).toReal), fun x =>
      ⟨(norm_physField_le hm (hf 3) x).trans (le_max_left _ _),
        (norm_fderiv_physField_le hm (hf 3) x).trans (le_max_right _ _)⟩⟩
  have hadv := advectionAt_physField_eq hm hs hf
  rw [hB _ hH1f hbd τ hτ, hadv]
  have hL := coe_heatDivFree_physField hR (memLp_one_advectionSymbol hm hs hf)
    (memLp_two_advectionSymbol hm hs hf) (advectionSymbol_neg hm hs hf) hτ
  have hn := Lp.coeFn_neg ((heatDivFree τ (toLpOrZero 2 (physField (advectionSymbol f))) : X) : L2C)
  filter_upwards [hL, hn] with ξ h1 h2
  have h3 : (((-heatDivFree τ (toLpOrZero 2 (physField (advectionSymbol f))) : X) : L2C) :
      Space → Coef) ξ =
      -(((heatDivFree τ (toLpOrZero 2 (physField (advectionSymbol f))) : X) : L2C) :
        Space → Coef) ξ := h2
  rw [h3, h1, nonlinSymbol, smul_neg]

end Breakdown.SmoothFlow
