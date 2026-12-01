/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Statement
public import EulerBlowup.Boundary.Stability.NonlinearStability

/-!
# The boundary blowup of 3D axisymmetric Euler, conditional on numerical bounds: the statements

## Motivation

What exactly does the Lean proof of the blowup of the 3D axisymmetric Euler equations in a
cylinder with a solid wall (Chen and Hou, Part I, Theorems 2 and 5) assume, and what does it
conclude (questions `bb-assumed` and `bb-euler` of the site)? This module states the two theorems
as propositions and proves nothing; `EulerBlowup/Boundary/Outline.lean` proves them.

## The idea

Near the wall `r = 1` and at a small scale, the axisymmetric Euler equations with swirl are a
perturbation of the 2D Boussinesq equations in the half-plane: the square of the angular
momentum plays the part of the temperature. Part I, Section 6 therefore truncates the Boussinesq
profile at a large radius and repeats the stability argument for the truncated profile, with
error terms that are small when the scale is small. The Euler theorems use the same profile, the
same finite-rank data and the same numerical bounds as the Boussinesq theorems, and two more
numerical facts.

The hypotheses are five:

* `P.Spec`, `D.Spec P B`, `VelocityEstimates P D B` and `NumericalBounds P D B`, as for the
  Boussinesq theorems
  (`BoussinesqBlowup/Boundary/Statement.lean`).
* `CylinderCertificates P D bV`: the two facts that the cylinder adds. The spatial rate of the
  profile is positive (`spatialRate_pos`, one number). The vorticities of the approximate
  space-time solutions have finite time-integrated weighted norms, bounded by numbers `bV`
  (`modeVorticity`; they are the inputs of the bound of the vorticity of `Ŵ₂` that Part I takes
  from (6.92), and the paper prints no values). The far-field damping margin of Part I (6.99) is
  not a hypothesis: it is positive by the Boussinesq bounds (`farDampingMargin_pos`).

There is no hypothesis on a truncation cutoff or on the auxiliary radius `ν₂` of the proof:
the proof module instantiates them (`stepCutoff`, `ν₂ = 1`).

## Main results (statements only)

* `StabilityFromBounds`: Part I, Theorem 5 in the corrected form `Stability P`, from the
  hypotheses (all profiles, data and budgets).
* `BlowupFromBounds`: Part I, Theorem 2 from the hypotheses: finite-time blowup of an
  axisymmetric flow in the cylinder from smooth data supported near the wall (an existence
  statement).

## Relations

`Euler.BoundaryBlowup.stabilityFromBounds` and `blowupFromBounds` in `Outline.lean` prove the
propositions from `stability_of_certificates` and `finiteTimeBlowup_of_certificates`. The
propositions of `BoussinesqBlowup/Boundary/Statement.lean` have the first four hypotheses only.

## What stays open

No instance of the hypotheses is proved in this library; see the Boussinesq statement module.
The statement `Stability P` differs from the printed Theorem 5 where its proof needs it; the
docstring of `Stability` lists the differences.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Boussinesq Boussinesq.BoundaryBlowup

set_option linter.missingDocs true

/-- **Part I, Theorem 5, conditional on the numerical bounds**: for every profile `P` with `P.Spec`,
all finite-rank data `D` with `D.Spec P B`, all budgets `B` with the velocity estimates and the
numerical bounds, and all numbers `bV` with the cylinder bounds, the truncated profile is
nonlinearly stable for the rescaled axisymmetric Euler equations near the wall (`Stability P`): data
near the truncated profile, at a small enough initial scale, have a global rescaled solution that
stays near it. -/
def StabilityFromBounds : Prop :=
  ∀ (P : FrozenProfile) (D : FiniteRankData) (B : Budgets D) (bV : D.Mode → ℝ),
    P.Spec → D.Spec P B → VelocityEstimates P D B → NumericalBounds P D B →
      CylinderCertificates P D bV → Stability P

/-- **Part I, Theorem 2, conditional on the numerical bounds**: if some profile, finite-rank
data, budgets and numbers `bV` satisfy the five hypotheses, then the axisymmetric Euler equations
in the cylinder `r ≤ 1` with a solid wall, `2`-periodic in `z`, have a classical solution from
smooth data supported in the half-disk `(r - 1)² + z² < 1/4` whose angular vorticity is unbounded
as `t → T⁻` for a finite `T` (`FiniteTimeBlowup`). -/
def BlowupFromBounds : Prop :=
  ∀ (P : FrozenProfile) (D : FiniteRankData) (B : Budgets D) (bV : D.Mode → ℝ),
    P.Spec → D.Spec P B → VelocityEstimates P D B → NumericalBounds P D B →
      CylinderCertificates P D bV → FiniteTimeBlowup

end Euler.BoundaryBlowup
