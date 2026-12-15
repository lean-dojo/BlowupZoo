/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Statement
public import EulerBlowup.Boundary.Stability.NonlinearStability

/-!
# Conditional theorems for the inviscid, unforced 3D axisymmetric Euler equations with swirl

## Motivation

Theorems 2 and 5 concern a periodic cylinder with a solid wall. Initially the swirl is even and
the angular vorticity odd in the axial coordinate. This module states the implications proved
in `Outline.lean`. The planar hypotheses include Part II estimates, the authors' code checks,
stored data and eleven open comparisons; neither theorem supplies these inputs.

## The idea

Near the wall `r = 1` and at a small scale, the axisymmetric Euler equations with swirl are a
perturbation of the inviscid, unforced 2D Boussinesq equations in the upper half-plane: the
square of the angular momentum plays the part of the temperature. Part I, Section 6 therefore
truncates the Boussinesq profile at a large radius and repeats the stability argument for the
truncated profile, with error terms that are small when the scale is small. The Euler theorems
use the same profile, the
same finite-rank data and the same numerical bounds as the Boussinesq theorems, and one more
numerical fact.

The hypotheses are five:

* `P.Spec`, `D.Spec P B`, `VelocityEstimates P D B` and `NumericalBounds P D B`, as for the
  Boussinesq theorems
  (`BoussinesqBlowup/Boundary/Statement.lean`).
* `CylinderCertificates P`: the fact that the cylinder adds. The spatial rate of the profile is
  positive (`spatialRate_pos`, one number). The far-field damping margin of Part I (6.99) is not
  a hypothesis: it is positive by the Boussinesq bounds (`farDampingMargin_pos`), and neither is
  the weighted bound of the vorticity of `Ŵ₂` that Part I takes from (6.92): it is proved from
  `P.Spec` and the Boussinesq bundle (`finiteRankVorticityBound_of_certificates`).

There is no hypothesis on a truncation cutoff or on the auxiliary radius `ν₂` of the proof:
`Stability P` and `StableCylinderBlowup P` hold for every cutoff, and the proof module applies
both theorems to `ν₂ = 1`.

Here `B` is the effective budget `raw.forStoppedProfile P`: the structural equality, the velocity
estimates and the regional numerical checks all use the same residual charges, fixed velocity
and full quotient.
`Budgets.forStoppedProfile_eq` recovers every previously paid budget.

## Main results (statements only)

* `StabilityFromBounds`: Part I, Theorem 5 of the version of 9 December 2026 in the form its
  proof gives, `Stability P`, from the hypotheses (all profiles, data and budgets, every truncation
  cutoff, a bound `S₀ ≥ ν` of the support), with its last sentence:
  smooth data of the class that blow up in the cylinder.
* `BlowupFromBounds`: Part I, Theorem 2 for the data of Theorem 5, `StableCylinderBlowup P`,
  from the hypotheses: for every truncation cutoff the class of smooth data of Theorem 5 is not
  empty, and the solution from every datum of it at a small initial scale blows up in the
  cylinder at a finite time, with finite energy, and on the closed cell of (6.12) its rescaling
  (6.10) stays near the truncated profile.

## Relations

`Euler.BoundaryBlowup.stabilityFromBounds` and `blowupFromBounds` in `Outline.lean` prove the
propositions from `stability_of_certificates` and `stableCylinderBlowup_of_certificates`. The
one-datum form `FiniteTimeBlowup` follows from `StableCylinderBlowup P` by
`StableCylinderBlowup.finiteTimeBlowup`. The
propositions of `BoussinesqBlowup/Boundary/Statement.lean` have the first four hypotheses only.

## What stays open

No instance of the hypotheses is proved in this library; see the Boussinesq statement module.
The statements follow Theorems 5 and 2 of the version of 9 December 2026; the module docstring of
`Interfaces/Statements.lean` lists where they differ (every cutoff, the bound `S₀` of the support,
the bounds `200 E_*` and `100 E_*` for the printed `201 E_*` and `101 E_*`; the condition (a) on
the axis is written on `0 ≤ y < ν/2`, which by continuity is the printed `y ≤ ν/2`) and in which
class the solution of the cylinder is the only one from its data (supports below `1/16` about the
wall point and an angular vorticity odd in `z`, `IsUniqueCylinderSolution`).
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Boussinesq Boussinesq.BoundaryBlowup

set_option linter.missingDocs true

/-- **Part I, Theorem 5, conditional on the numerical bounds**: for every profile `P` with `P.Spec`,
all finite-rank data `D` with `D.Spec P B`, all budgets `B` with the velocity estimates and the
numerical bounds, and with the cylinder bound `c̄_l > 0`, the truncated profile is
nonlinearly stable for the rescaled axisymmetric Euler equations near the wall (`Stability P`): for
every truncation cutoff there is a radius `ν` at which data near the truncated profile, at a small
enough initial scale, have a global rescaled solution that stays near it, with the rates of the
printed theorem. Its last sentence gives one smooth datum of the class that blows up in the cylinder
at every sufficiently small initial scale. -/
def StabilityFromBounds : Prop :=
  ∀ (P : FrozenProfile) (D : FiniteRankData) (raw : Budgets D),
    let B := raw.forStoppedProfile P
    P.Spec → D.Spec P B → VelocityEstimates P D B → NumericalBounds P D B →
      CylinderCertificates P → Stability P

/-- **Part I, Theorem 2, conditional on the numerical bounds**: if a profile, finite-rank data,
and budgets satisfy the five hypotheses, then solutions near the profile blow up
stably in the cylinder (`StableCylinderBlowup P`): for every truncation cutoff there is `ν > 1`
such that the smooth data of Theorem 5 exist, and for every bound `S₀ ≥ ν` of the support every
such datum at a small enough initial scale gives a classical solution of the inviscid, unforced
3D axisymmetric Euler equations with swirl in the periodic cylinder `r ≤ 1` with a solid wall.
The initial swirl is even and the angular vorticity odd in `z`. The smooth data have period `2` and
vanish in one period `|z| ≤ 1` where `(r - 1)² + z² ≥ 1/64`. The velocity has finite energy and
the angular vorticity is unbounded as `t → T⁻` for a finite `T`. On the closed cell of (6.12)
the initial data are the dilated datum, `r u^θ₀ = √C₀ a₀` and `ω^θ₀ = r ω₀`, and at every
rescaled time, with the factors of (6.10), its angular vorticity, the square of its angular
momentum and its stream function are the rescaled fields, which satisfy the bounds of Theorem 5
around the truncated profile. -/
def BlowupFromBounds : Prop :=
  ∀ (P : FrozenProfile) (D : FiniteRankData) (raw : Budgets D),
    let B := raw.forStoppedProfile P
    P.Spec → D.Spec P B → VelocityEstimates P D B → NumericalBounds P D B →
      CylinderCertificates P → StableCylinderBlowup P

end Euler.BoundaryBlowup
