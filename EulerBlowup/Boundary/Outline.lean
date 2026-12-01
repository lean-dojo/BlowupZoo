/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Statement
public import EulerBlowup.Boundary.Blowup.FiniteTime
public import EulerBlowup.Boundary.Interfaces.TruncationCutoff
import Questions.BoundaryBlowup

/-!
# The boundary blowup of 3D axisymmetric Euler, conditional on numerical bounds: the outline

## Motivation

Does the blowup of the 3D axisymmetric Euler equations in a cylinder with a solid wall (Chen and
Hou, Part I, Theorem 2) follow, with every step checked, from the numerical bounds of the
Boussinesq theorem and two more numerical facts (questions `bb-proved` and `bb-euler` of the
site)? This module answers yes for the analytic part: it proves the two propositions of
`EulerBlowup/Boundary/Statement.lean` and names the theorem of each step.

## The idea

The flow is axisymmetric with swirl in the cylinder `r ≤ 1`, periodic in `z`. In the variables
`x = z / C_l`, `y = (1 - r) / C_l` near the wall, the angular vorticity over `r` and the square
of the angular momentum solve a system that tends to the 2D Boussinesq system in the half-plane
as the scale `C_l` tends to zero (Part I, Section 6.1; the folder `Normalization` and the files
`DynamicRescaling`, `RescaledSystem`).

1. **Local theory near the wall.** The system is locally well posed for data supported near the
   wall, with a continuation criterion (`wallWellPosedness`, the folder `LocalTheory`). It is
   built on the half-plane theory for a general velocity law of `PDE/Fluid/HalfPlaneSystem`,
   with the velocity law of the cell.
2. **The elliptic estimates.** The stream function of the cylinder is compared with the stream
   function of the half-plane: localization of the elliptic equation, gradient and Hessian
   bounds, and the expansion at the origin (Part I, Propositions 6.6 to 6.9, the folder
   `Localized`), then the comparison of the 3D velocity with the planar velocity of the same
   vorticity (Part I, Lemmas 6.11 and 6.12, the folder `Velocity`).
3. **The truncated profile.** The Boussinesq profile is multiplied by a cutoff at the radius `ν`
   (Part I (6.64) to (6.66)). The cutoff exists (`isTruncationCutoff_stepCutoff`).
4. **The bootstrap.** Every term of the Boussinesq energy estimate is compared with its Euler
   counterpart; the differences are bounded by a constant times `ν^{-γ} + C_l S`, which is below
   the margins of the Boussinesq inequalities for `ν` large and the scale small
   (Part I, Sections 6.4.4 to 6.4.9; `exists_bootstrapEstimates`, `exists_closingEstimates`,
   `exists_closing_of_certificates`). Beyond the truncation radius the far-field damping margin
   closes the estimate; it is positive by the Boussinesq bounds (`farDampingMargin_pos`).
5. **Theorem 5.** The solution is global in rescaled time and stays near the truncated profile
   (`stability_of_certificates`).
6. **Blowup.** Smooth data near the truncated profile exist (`exists_smooth_admissibleData`).
   The physical time is the integral of the vorticity scale, which converges because the
   vorticity rate stays negative; the solution near the wall is lifted to an axisymmetric
   solution of the cylinder (the files `Lift` and `LiftSolution`), whose vorticity is unbounded
   at the finite time (`finiteTimeBlowup_of_isGlobalWallSolution`,
   `finiteTimeBlowup_of_certificates`).

## Main results

* `stabilityFromBounds`: Part I, Theorem 5 (corrected form) for all profiles, data, budgets and
  numbers `bV` with the hypotheses.
* `blowupFromBounds`: Part I, Theorem 2, the same scope; an existence statement.

Both are conditional: no instance of the hypotheses is proved here.

## Relations

The two theorems are `stability_of_certificates` and `finiteTimeBlowup_of_certificates` applied to
the bundle made of `D.Spec P B`, `VelocityEstimates P D B` and `NumericalBounds P D B`, to the
cutoff `stepCutoff` and to `ν₂ = 1`, with `c̄_l > 0` taken from the cylinder bounds. They use the
Boussinesq estimates through the bundle: the Euler bootstrap compares with the Boussinesq budgets
and does not repeat them. The tags below (`Questions.Answers`) name the theorems that answer
each question of `Questions.BoundaryBlowup`, each with a word for how much it covers and, for a
conditional one, its open hypothesis after `assuming`, for the command `#questions`.

## What stays open

The velocity estimates and the numerical bounds, as for Boussinesq, and the two cylinder facts; of
these the time-integrated norms of the mode vorticities need the approximate space-time solutions.
The constants `ν` and the initial scale are not computed: Part I (6.112) makes `ν` very large.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Boussinesq Boussinesq.BoundaryBlowup

set_option linter.missingDocs true

/-- **Part I, Theorem 5, conditional on the numerical bounds.** For every profile, finite-rank data,
budgets and numbers `bV` with `P.Spec`, `D.Spec P B`, the velocity estimates, the numerical bounds
and the cylinder bounds, the truncated profile is stable for the rescaled Euler system near the
wall. It matters because the Euler blowup is this stability at one datum. Proof:
`stability_of_certificates` for the cutoff `stepCutoff` and `ν₂ = 1`. -/
theorem stabilityFromBounds : StabilityFromBounds :=
  fun _ _ _ _ hP hD hV hN hE ↦ stability_of_certificates ⟨hD, hV, hN⟩ hP hE
    isTruncationCutoff_stepCutoff one_pos

/-- **Part I, Theorem 2, conditional on the numerical bounds.** If a profile, finite-rank data,
budgets and numbers `bV` satisfy the five hypotheses, the 3D axisymmetric Euler equations in the
cylinder with a solid wall have a classical solution from smooth data supported near the wall
whose angular vorticity is unbounded at a finite time. Proof: `finiteTimeBlowup_of_certificates`,
which takes smooth data near the truncated profile, applies the closing argument of Theorem 5
and lifts the solution near the wall to the cylinder. -/
theorem blowupFromBounds : BlowupFromBounds :=
  fun _ _ _ _ hP hD hV hN hE ↦ finiteTimeBlowup_of_certificates ⟨hD, hV, hN⟩ hP hE
    isTruncationCutoff_stepCutoff one_pos

/-! ### Which theorem answers which question -/

attribute [answers "bb-proved" "bb-euler" : all assuming "the Boussinesq and the cylinder bounds"]
  stabilityFromBounds blowupFromBounds

-- one explicit cutoff, which the two theorems above are applied to
attribute [answers "bb-euler" : construction] isTruncationCutoff_stepCutoff

attribute [answers "bb-steps" : all] wallWellPosedness

-- the steps that take the Boussinesq bundle `Certificates P D B`, and some the cylinder bounds
attribute [answers "bb-steps" : all assuming "the Boussinesq bounds and the mode vorticity budgets"]
  exists_bootstrapEstimates

attribute [answers "bb-steps" : all assuming "the velocity estimates and the numerical bounds"]
  exists_closingEstimates

attribute [answers "bb-steps" : all assuming "the Boussinesq and the cylinder bounds"]
  exists_closing_of_certificates stability_of_certificates

-- the return to physical time: a blowup from a global wall solution near the truncated profile
-- and the bounds `hcl`, `hrate` and `hxp` of the profile
attribute [answers "bb-steps" : all assuming "a global wall solution and bounds of the profile"]
  finiteTimeBlowup_of_isGlobalWallSolution

attribute [answers "bb-steps" : all assuming "the Boussinesq and the cylinder bounds"]
  finiteTimeBlowup_of_certificates

-- the data are built in the proof: an existence statement with that witness
attribute [answers "bb-steps" : construction] exists_smooth_admissibleData

end Euler.BoundaryBlowup
