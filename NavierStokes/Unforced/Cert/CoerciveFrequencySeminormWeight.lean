/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveFrequencySeminormWeightSlice
public import NavierStokes.Unforced.Cert.CoercivePerturbationFactsProof

/-!
# A perturbation is square integrable against the weight `1/(1 + |y|²)`

The velocity of a perturbation is in `L⁶` in space at almost every time and need not be square
integrable, so the bounds of its modes use a weighted `L²` bound instead.
`Breakdown.Coercive.FrequencySeminorm.Internal.weighted_velocity_lt_top` is that bound: for every
perturbation, `∫₀¹ ∫ |v(σ, y)|²/(1 + |y|²) dy dσ` is finite.
`NavierStokes.Unforced.Cert.CoerciveFrequencySeminorm`,
`NavierStokes.Unforced.Cert.CoerciveFrequencySeminormBound` and
`NavierStokes.Unforced.Cert.CoerciveSmoothApproxClass` use it.

## Motivation

A perturbation is in `L⁶` in space at almost every time, and it need not be square integrable.
The bounds of its velocity modes need a weighted `L²` bound instead. This module proves that
bound. It serves the coercive estimate of a certificate (question `unforced`): the frequency
seminorm is finite, and a perturbation lies in the class that smooth perturbations approximate.
The certificate, coercive and cell chains reach it.

## The idea

At almost every time `σ` the slice `v(σ)` is divergence free and in `L⁶`, and its weak gradient
`G(σ)` is in `L²`. For such a field the Hardy inequality
`∫ |f|²/(1 + |y|²) ≤ 4 ∫ |∇f|²` holds (`slice_weighted_sq_le`). Integration over one period
gives `∫₀¹∫ |v|²/(1 + |y|²) ≤ 4 ∫₀¹∫ |G|²`, and the right side is finite by the definition of a
perturbation.

## Main results

The module has one declaration.

* **all** `Breakdown.Coercive.FrequencySeminorm.Internal.weighted_velocity_lt_top`: for every
  perturbation, `∫₀¹ ∫ |v(σ, y)|²/(1 + |y|²) dy dσ < ∞`.

## Relations

The proof uses `Breakdown.Coercive.FrequencySeminorm.Internal.slice_weighted_sq_le` of
`NavierStokes.Unforced.Cert.CoerciveFrequencySeminormWeightSlice` and
`Breakdown.Coercive.Internal.PerturbationFacts.ae_matSq_lt_top` of
`NavierStokes.Unforced.Cert.CoercivePerturbationFactsProof`. The bound is used in
`NavierStokes.Unforced.Cert.CoerciveFrequencySeminorm`,
`NavierStokes.Unforced.Cert.CoerciveFrequencySeminormBound` and
`NavierStokes.Unforced.Cert.CoerciveSmoothApproxClass`.

## What stays open

Nothing: the bound holds for every perturbation.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace Coercive

namespace FrequencySeminorm

namespace Internal

/-- For every perturbation, `∫₀¹ ∫ |v(σ, y)|²/(1 + |y|²) dy dσ` is finite. The proof applies the
Hardy inequality `slice_weighted_sq_le` at almost every time, which bounds the integral over `ℝ³` by
`4 ∫ |G(σ)|²`, and then integrates over one period, where `∫₀¹ ∫ |G|²` is finite by the definition
of a perturbation. -/
theorem weighted_velocity_lt_top {Γ : Set Symmetry} {P : ℝ} {v : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {g : ℝ → Space → Space} (hv : IsPerturbation Γ P v G H g) :
    periodLIntegral (fun σ y => ‖v σ y‖ ^ 2 / (1 + ‖y‖ ^ 2)) < ⊤ := by
  unfold periodLIntegral
  calc _ ≤ ∫⁻ σ in Set.Icc (0 : ℝ) 1, 4 * ∫⁻ y, ENNReal.ofReal (matSq (G σ y)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae hv.weak_gradient, ae_restrict_of_ae hv.divergence_free,
          ae_restrict_of_ae hv.sixth_power,
          Breakdown.Coercive.Internal.PerturbationFacts.ae_matSq_lt_top hv] with σ h1 h2 h3 h4
        exact slice_weighted_sq_le h1 h2 h3 h4
    _ = 4 * periodLIntegral (fun σ y => matSq (G σ y)) := lintegral_const_mul' _ _ (by simp)
    _ < ⊤ := ENNReal.mul_lt_top (by simp) hv.gradient_finite

end Internal

end FrequencySeminorm

end Coercive

end Breakdown
