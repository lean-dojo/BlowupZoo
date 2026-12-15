/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Statement
public import EulerBlowup.Boundary.Blowup.FiniteTime
public import EulerBlowup.Boundary.Interfaces.TruncationCutoff
import BoussinesqBlowup.Boundary.FiniteRank.ResidualPaths.Formal.Receipt
import Questions.BoundaryBlowup

/-!
# Conditional boundary blowup for the inviscid, unforced 3D axisymmetric Euler equations with swirl

## Motivation

Theorems 2 and 5 concern a periodic cylinder with a solid wall; the initial swirl is even and
the angular vorticity odd in the axial coordinate. Both theorems assume the planar hypotheses,
including Part II estimates and the authors' code checks, and positivity of the profile's spatial
dilation rate. Eleven planar comparisons remain open. This outline proves the two implications
in `Statement.lean` and names the theorem for each step.

## The idea

The flow is axisymmetric with swirl in the cylinder `r ≤ 1`, periodic in `z`. In the variables
`x = z / C_l`, `y = (1 - r) / C_l` near the wall, the angular vorticity over `r` and the square
of the angular momentum solve a system that tends to the inviscid, unforced 2D Boussinesq
equations in the upper half-plane as the scale `C_l` tends to zero (Part I, Section 6.1;
the folder `Normalization` and the files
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
3. **The truncated profile.** The Boussinesq profile, its temperature shifted first by the
   constant `m_ν`, is multiplied by a cutoff at the radius `ν` (Part I (6.64) to (6.66)):
   `ω̄₀ = χ_ν ω̄`, `θ̄₀ = χ_ν (m_ν + θ̄)`. The cutoff exists (`isTruncationCutoff_stepCutoff`).
4. **The bootstrap.** Every term of the Boussinesq energy estimate is compared with its Euler
   counterpart; the differences are bounded by a constant times `ν^{-γ} + C_l S`, which is below
   the margins of the Boussinesq inequalities for `ν` large and the scale small
   (Part I, Sections 6.4.4 to 6.4.9; `exists_bootstrapEstimates`, `exists_closingEstimates`,
   `exists_closing_of_certificates`). Beyond the truncation radius the far-field damping margin
   closes the estimate; it is positive by the Boussinesq bounds (`farDampingMargin_pos`).
5. **Theorem 5.** The solution is global in rescaled time and stays near the truncated profile
   (`exists_stabilityAt_of_certificates`); with step 6 this is Theorem 5 in the form its proof
   gives (every cutoff, a bound `S₀ ≥ ν` of the support), its last
   sentence included (`stability_of_certificates`).
6. **Blowup.** Smooth data near the truncated profile exist (`exists_smooth_admissibleData`).
   The physical time is the integral of the vorticity scale, which converges because the
   vorticity rate stays negative; the solution near the wall is lifted to an axisymmetric
   solution of the cylinder (the files `Lift` and `LiftSolution`), whose vorticity is unbounded
   at the finite time, with finite energy, and whose rescaling (6.10) on the closed cell of
   (6.12) is the rescaled solution near the truncated profile
   (`blowsUpInCylinder_of_isGlobalWallSolution`, `stableCylinderBlowup_of_certificates`). The
   physical solution is the one that the lift gives, and it is the only one of the class whose
   swirl and angular vorticity stay near the wall point and whose angular vorticity is odd in
   `z` (`IsClassicalAxisymmetricSolutionOn.isUniqueCylinderSolution`); uniqueness among all
   classical solutions in the cylinder is not stated.

## Main results

* `stabilityFromBounds`: Part I, Theorem 5 of the version of 9 December 2026 in the form its
  proof gives, its last sentence included, for all profiles, data and budgets with the hypotheses
  and all truncation cutoffs.
* `blowupFromBounds`: Part I, Theorem 2 for the data of Theorem 5, the same scope: the class of
  data is not empty, and from every datum of it at a small initial scale some smooth physical
  data near the wall, fixed on the closed cell of (6.12) by the datum, have a solution that
  blows up.

Both are conditional: no instance of the hypotheses is proved here.

## Relations

The two theorems are `stability_of_certificates` and `stableCylinderBlowup_of_certificates`
applied to the bundle made of `D.Spec P B`, `VelocityEstimates P D B` and
`NumericalBounds P D B` and to `ν₂ = 1`, with `c̄_l > 0` taken from the cylinder bound. Both
conclusions quantify over all truncation cutoffs, and such cutoffs exist
(`isTruncationCutoff_stepCutoff`). They use the Boussinesq estimates through the bundle: the
Euler bootstrap compares with the Boussinesq budgets and does not repeat them. The tags below
(`Questions.Answers`) name the theorems that answer each question of `Questions.BoundaryBlowup`,
each with a word for how much it covers and, for a conditional one, its open hypothesis after
`assuming`, for the command `#questions`.

## What stays open

The velocity estimates and the numerical bounds, as for Boussinesq, and the cylinder fact
`c̄_l > 0`. The weighted bound of the vorticity of `Ŵ₂` that Part I takes from (6.92) is proved
from `P.Spec` and the Boussinesq bundle (`finiteRankVorticityBound_of_certificates`). The constants
`ν` and the initial scale are not computed: Part I (6.113) makes `ν` very large.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Boussinesq Boussinesq.BoundaryBlowup

set_option linter.missingDocs true

/-- **Part I, Theorem 5, conditional on the numerical bounds.** For every profile, finite-rank data
and budgets with `P.Spec`, `D.Spec P B`, the velocity estimates, the numerical bounds and the
cylinder bound `c̄_l > 0`, the truncated profile is stable for the rescaled Euler system near the
wall, for every truncation cutoff, and smooth data of the class blow up in the cylinder at the
radius of the stability. It matters because the Euler blowup is this stability at one datum,
with the negative vorticity rate and the lift to the cylinder.
Proof: `stability_of_certificates` at `ν₂ = 1`. -/
theorem stabilityFromBounds : StabilityFromBounds :=
  fun _ _ raw hP hD hV hN hE ↦
    let cert := Boussinesq.BoundaryBlowup.Certificates.ofProfile raw hP hD hV hN
    stability_of_certificates cert hP hE one_pos

/-- **Part I, Theorem 2, conditional on the numerical bounds.** If a profile, finite-rank data,
and budgets satisfy the five hypotheses, then for every truncation cutoff the smooth
data of Theorem 5 exist, and every one of them at a small initial scale gives a classical
solution of the inviscid, unforced 3D axisymmetric Euler equations with swirl in a periodic
cylinder with a solid wall. The smooth initial data are supported near the wall and agree with
the dilated datum on the closed cell of (6.12); the swirl is even and the angular vorticity odd
in the axial coordinate. The solution has finite energy, its angular vorticity is unbounded at a
finite time, and its rescaling (6.10) on that cell stays near the truncated profile. Proof:
`stableCylinderBlowup_of_certificates`, which applies the closing argument of Theorem 5 to every
datum and lifts the solution near the wall to the cylinder. -/
theorem blowupFromBounds : BlowupFromBounds :=
  fun _ _ raw hP hD hV hN hE ↦
    let cert := Boussinesq.BoundaryBlowup.Certificates.ofProfile raw hP hD hV hN
    stableCylinderBlowup_of_certificates cert hP hE one_pos

/-! ### Which theorem answers which question -/

attribute [answers "bb-proved" "bb-euler" : all assuming "the Boussinesq and the cylinder bounds"]
  stabilityFromBounds blowupFromBounds

-- one explicit cutoff: the cutoffs over which both theorems above quantify exist
attribute [answers "bb-euler" : construction] isTruncationCutoff_stepCutoff

attribute [answers "bb-steps" : all] wallWellPosedness

-- the steps that take the Boussinesq bundle `Certificates P D B`, and some the cylinder bound
attribute [answers "bb-steps" : all assuming "the Boussinesq bounds"]
  exists_bootstrapEstimates

attribute [answers "bb-steps" : all assuming "the velocity estimates and the numerical bounds"]
  exists_closingEstimates

attribute [answers "bb-steps" : all assuming "the Boussinesq and the cylinder bounds"]
  exists_closing_of_certificates exists_stabilityAt_of_certificates stability_of_certificates

-- the return to physical time: a blowup from a global wall solution near the truncated profile
-- and the bounds `hcl`, `hrate` and `hxp` of the profile
attribute [answers "bb-steps" : all assuming "a global wall solution and bounds of the profile"]
  blowsUpInCylinder_of_isGlobalWallSolution

attribute [answers "bb-steps" : all assuming "the Boussinesq and the cylinder bounds"]
  stableCylinderBlowup_of_certificates finiteTimeBlowup_of_certificates

-- the data are built in the proof: an existence statement with that witness
attribute [answers "bb-steps" : construction] exists_smooth_admissibleData

end Euler.BoundaryBlowup
