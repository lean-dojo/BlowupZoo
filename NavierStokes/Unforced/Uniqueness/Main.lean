/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.Blowup
public import NavierStokes.Unforced.Uniqueness.Scaling

/-!
# The statement on `ℝ³` from the transfer theorem, a profile and a regular realization

For an arbitrary realization with a reading map `vel` into `L⁶`, the step from a profile to the
breakdown statement on `ℝ³` is proved here as an implication.
`Breakdown.breakdownOnSpace_of_exports` says: if `TransferHolds` and `ProfileOrbitHolds` hold and
the realization has `FieldReading` and `MildRegular`, then `PeriodicSimilarityProfileExists` implies
`BreakdownOnSpace`. `Breakdown.breakdownOnSpace_of_profile` of
`NavierStokes.Unforced.Uniqueness.Space` applies it to the realization on the Fourier side, and the
existence of a profile stays a hypothesis.

## Motivation

Which properties of an abstract realization are enough to pass from a profile to the
breakdown statement on `ℝ³`? (question `unforced`) This module states the implication for an
arbitrary realization. It is the last abstract step of the chain `space`.

## The idea

For viscosity one, the transfer theorem and the uniqueness of smooth solutions of bounded
energy give a smooth, compactly supported, divergence-free datum from which no smooth
solution has bounded energy. The Navier–Stokes equations are invariant under the scaling
that changes the viscosity: a solution with viscosity `ν` from `ν u₀` gives a solution with
viscosity one from `u₀`. So the datum `ν u₀` has no smooth solution of bounded energy for
the viscosity `ν`, for every `ν > 0`.

## Main results

* **all** `Breakdown.breakdownOnSpace_of_exports`: if `TransferHolds` and `ProfileOrbitHolds`
  hold and a realization on a Hilbert space with a reading map `vel` has `FieldReading` and
  `MildRegular`, then `PeriodicSimilarityProfileExists` implies `BreakdownOnSpace`.

## Relations

The theorem composes `Breakdown.noBoundedSmoothSolution_of_exports` of
`NavierStokes.Unforced.Uniqueness.Blowup` with `Breakdown.breakdownOnSpace_of_unit_viscosity`
of `NavierStokes.Unforced.Uniqueness.Scaling`. `Breakdown.breakdownOnSpace_of_profile` of
`NavierStokes.Unforced.Uniqueness.Space` applies it to the realization on the Fourier side,
with `Breakdown.transferHolds_of_dichotomy` and `Breakdown.dichotomyHolds`.

## What stays open

The theorem is an implication from the existence of a profile
(`Breakdown.PeriodicSimilarityProfileExists`). No profile is constructed in the library.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Set Real

noncomputable section

namespace Breakdown

/-- A profile implies breakdown on `ℝ³`, for a realization with `FieldReading` and `MildRegular`.
The hypotheses are `TransferHolds`, `ProfileOrbitHolds` and a realization `Rlz` on a Hilbert space
with a map `vel` into `L⁶` that has `FieldReading Rlz vel` and `MildRegular Rlz vel`; the conclusion
is `PeriodicSimilarityProfileExists → BreakdownOnSpace`. The proof is
`Breakdown.breakdownOnSpace_of_unit_viscosity`, the passage from the viscosity one to every `ν > 0`
by scaling, applied to the datum of `Breakdown.noBoundedSmoothSolution_of_exports`, which has no
smooth solution of bounded energy for the viscosity one. -/
theorem breakdownOnSpace_of_exports (hT : TransferHolds) (hP : ProfileOrbitHolds)
    {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (Rlz : Realization X) (vel : X →L[ℝ] Lp (α := Space) Space 6) (hF : FieldReading Rlz vel)
    (hR : MildRegular Rlz vel) : PeriodicSimilarityProfileExists → BreakdownOnSpace := fun hW =>
  breakdownOnSpace_of_unit_viscosity (noBoundedSmoothSolution_of_exports hT hP Rlz vel hF hR hW)

end Breakdown
