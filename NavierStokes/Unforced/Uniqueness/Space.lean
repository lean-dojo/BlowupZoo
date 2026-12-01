/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.Main
public import NavierStokes.Unforced.Uniqueness.RegGlue
public import NavierStokes.Unforced.FreqTr.Realization
public import NavierStokes.Unforced.Transfer.Exports
public import NavierStokes.Unforced.Spectral.RealDichotomy
public import NavierStokes.Unforced.Profile.Orbit
public import PDE.Analysis.Complex.Definitions

/-!
# From a profile to the breakdown on `ℝ³`

If a smooth profile exists, then for every viscosity there are smooth, compactly supported,
divergence-free data without a global smooth solution of bounded energy. This is
`Breakdown.breakdownOnSpace_of_profile`, the implication
`PeriodicSimilarityProfileExists → BreakdownOnSpace`; the profile is a hypothesis which Lean does
not prove. The proof feeds the Fourier realization into the abstract argument, with
`Breakdown.fieldReading_realization` and `Breakdown.mildRegular_realization` for its two properties.
`Breakdown.breakdown_on_space` in `NavierStokes.Unforced.Solution` restates the theorem.

## Motivation

This module closes the chain from a profile to the statement on `ℝ³`: if a smooth profile
exists, then for every viscosity there are smooth, compactly supported, divergence-free data
without a global smooth solution of bounded energy. It is the end of the chain behind
`Breakdown.breakdown_on_space` (question `unforced`).

## The idea

The abstract argument needs a realization of the equations in a Hilbert space, a reading of
the velocity from that space, and two properties: the reading is injective and commutes with
rotations and dilations, and a mild solution from a test field is a smooth solution with
bounded energy and gradient. The module supplies the Fourier realization and checks the two
properties from the theorems of the folder `FreqTr` and from the regularity theory of this
folder. With the transfer theorem and the orbit of a profile, the abstract argument gives data
without a solution for viscosity one, and scaling gives every viscosity.

## Main results

* **all** `Breakdown.fieldReading_realization`: the velocity of the Fourier realization vanishes
  only at zero and commutes with rotations and dilations.
* **all** `Breakdown.mildRegular_realization`: in the Fourier realization, every mild solution
  on `[0, T]` from the embedding of a test field is, almost everywhere at each time, the
  velocity of a smooth solution on `[0, T]` with bounded energy and bounded gradient.
* **all** `Breakdown.breakdownOnSpace_of_profile`: if a profile exists
  (`PeriodicSimilarityProfileExists`), then the breakdown statement on `ℝ³` holds
  (`BreakdownOnSpace`).

## Relations

Uses `Breakdown.breakdownOnSpace_of_exports` of `NavierStokes.Unforced.Uniqueness.Main`,
`Breakdown.SmoothFlow.mildRegular_of_freq` of `NavierStokes.Unforced.Uniqueness.RegGlue`,
`Breakdown.transferHolds_of_dichotomy`, `Breakdown.dichotomyHolds`,
`Breakdown.profileOrbit_holds` and the theorems on `Breakdown.Freq.realization` of the folder
`FreqTr`. `Breakdown.breakdownOnSpace_of_profile` is used by `NavierStokes.Unforced.Solution` for
`Breakdown.breakdown_on_space`; the first two statements are used by
`NavierStokes.Unforced.Weak.OrbitBreakdown`.

## What stays open

The existence of a profile. It is the hypothesis of the theorem; no profile is constructed in
the library, and a certificate that would give one is not released.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

/-- The velocity of the Fourier realization vanishes only at zero and commutes with rotations and
dilations. -/
theorem fieldReading_realization : FieldReading Freq.realization Freq.velocity where
  injective := Freq.velocityInjective_holds
  rot := Freq.velocityCov_holds.1
  dil := Freq.velocityCov_holds.2

/-- In the Fourier realization, a mild solution from a test field has the velocity of a smooth
solution. For every test field `φ`, every `T > 0` and every mild solution `u` on `[0, T]` with `u 0`
the embedding of `φ`, there are `U` and `P` with `IsSolutionOn T U P`, `U 0 = φ`,
`EnergyBoundedOn T U`, `GradientBoundedOn T U`, and `Freq.velocity (u t) = U t` almost everywhere
for each `t` in `[0, T]`. The proof is `SmoothFlow.mildRegular_of_freq` applied to
`Freq.realization`, with the facts `Freq.heat_holds`, `Freq.fieldOpRealized`,
`Freq.h1Consistency_holds`, `Freq.bilinH1Formula_holds` and `Freq.bilin_holds` of the Fourier
realization. -/
theorem mildRegular_realization : MildRegular Freq.realization Freq.velocity :=
  SmoothFlow.mildRegular_of_freq Freq.realization (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    Freq.heat_holds Breakdown.Freq.fieldOpRealized Freq.h1Consistency_holds Freq.bilinH1Formula_holds
    Freq.bilin_holds.1 Freq.bilin_holds.2

/-- If a profile exists, then the breakdown statement on `ℝ³` holds. That is
`PeriodicSimilarityProfileExists → BreakdownOnSpace`: for every viscosity `ν > 0` there are smooth,
compactly supported, divergence-free data without a global smooth solution of bounded energy, and
the profile is a hypothesis which Lean does not prove. The proof is `breakdownOnSpace_of_exports`
applied to `transferHolds_of_dichotomy dichotomyHolds`, `profileOrbit_holds`, the Fourier
realization `Freq.realization` with `Freq.velocity`, `fieldReading_realization` and
`mildRegular_realization`. -/
theorem breakdownOnSpace_of_profile : PeriodicSimilarityProfileExists → BreakdownOnSpace :=
  breakdownOnSpace_of_exports (transferHolds_of_dichotomy dichotomyHolds) profileOrbit_holds
    Freq.realization Freq.velocity fieldReading_realization mildRegular_realization

end Breakdown
