/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Rescaling
import AffineCore.Outline
import AffineCore.Design.Proofs.DesignParams.AdmissibleInhabited

-- The copyright header ends with the notice that the file is modified from fluid_lean, which
-- Mathlib's header linter does not accept after the authors line.
set_option linter.style.header false

/-!
# Outline of the proof of the planar Boussinesq blowup

The blowup theorem `GradientBlowup` (`BoussinesqBlowup.Main`) gives, for every buoyancy constant
`κ > 0`, a classical solution of the forced Boussinesq system in the plane with odd, compactly
supported data and smooth forces whose temperature gradient becomes unbounded at a finite time
`T` while the temperature stays bounded and the vorticity becomes unbounded, and which is unique in
the Lipschitz class `InLipschitzClass` before `T`. This module proves it from the affine-core
theorem `AffineCore.StaircaseBlowupStatement.proof` in two steps.

## The steps

1. The buoyancy constant `1`: `BoussinesqBlowup.gradientBlowupAt_one_of_affineCore`. The affine-core
   theorem gives, for every amplitude `A₀ ≥ 1` and every radial cutoff `χ₀`, a solution at `κ = 1`
   from the datum `AffineCore.thetaIn A₀ χ₀` at rest, with a staircase and every clause of
   `GradientBlowupAt 1`. We take `A₀ = 1` and the cutoff of the admissible design
   `AffineCore.DesignParams.AdmissibleInhabited.designW_admissible`, and drop the six clauses that
   `GradientBlowupAt` does not have: the two on the datum, the common ball outside of which the
   temperature, the vorticity and the forces vanish, the Biot-Savart law, the pressure at the
   origin, and the gradient bound for all times near `T`.
2. Every buoyancy constant: `BoussinesqBlowup.boussinesq_rescale`
   (`BoussinesqBlowup.Rescaling`) multiplies the temperature and its force by `1 / κ` and keeps the
   flow and the time `T`, in `BoussinesqBlowup.gradientBlowup_of_affineCore`.

## Main results

* `BoussinesqBlowup.gradientBlowupAt_one_of_affineCore`: the body `GradientBlowupAt 1` of the
  statement at `κ = 1`.
* `BoussinesqBlowup.gradientBlowup_of_affineCore`: `GradientBlowup`, for every `κ > 0`.
* `BoussinesqBlowup.Num.Cert.gradientBlowup` (in `BoussinesqBlowup.Num.Cert.Final01`): the same
  theorem under the name that `BoussinesqBlowup.Solution` reads.
* `boussinesq_smooth_force_blowup`: the statement of the Comparator challenge
  `ComparatorChallenges/BoussinesqBlowup.lean`, read off `BoussinesqBlowup.Num.Cert.gradientBlowup`
  in `BoussinesqBlowup.Solution`.

## The original proof

The original proof builds the solution in the plane: a tower of layers, each a stage of the
reduced system whose landing windows are certified by interval arithmetic on eight cells of the
box of stage parameters. It is the library `BoussinesqBlowupOriginal` in
`BoussinesqBlowup/Original/`, which is not a default target, and it proves the same proposition
under the name `BoussinesqBlowup.Original.boussinesq_smooth_force_blowup`: every definition of
the statement is in `BoussinesqBlowup.Main`, which both libraries import. Its modules keep their
declaration names, so they cannot be imported together with the default modules of the same
paths. The default library keeps the part of the planar machinery that the libraries `AffineCore`
and `EulerBlowup` use, with the stage box restricted to the first cell.

## Layout

* `Main`: the statement `GradientBlowup` and the objects it is stated with.
* `Rescaling`: the body `GradientBlowupAt κ` of the statement and the rescaling of the buoyancy
  constant.
* `Outline`: this module.
* `Solution`: the solution of the Comparator challenge.

The other directories hold the planar objects and estimates that the affine-core proof
(`AffineCore/`) and the forced Euler proof (`EulerBlowup/`) use. The theorem of this module reads
them only through the affine-core proof.

* `Basic`, `Elementary`, `Reduced` and `OverTiltProfile`: elementary facts about the objects of the
  statement, elementary real bounds, the reduced stage equation and the hump profile.
* `Analysis`: `C^k` norms, Taylor expansions, polynomial transport, presentations, and the calculus
  of families of fields along a path.
* `Kit`: ordinary differential and Volterra equations, continuity arguments and gluing, linear
  propagators, derivative bounds from mixed bounds or with a weight, and parameter integrals.
* `Hypotheses`: the literature propositions `BoussinesqBlowup.PotentialTheoryR2` and
  `BoussinesqBlowup.BogovskiiAnnulusR2`, the planar Biot-Savart law and the kernel of the Leray
  projection.
* `Lit`: the proofs of the literature propositions, `BoussinesqBlowup.Lit.potential_theory_R2`
  and `BoussinesqBlowup.Lit.bogovskii_annulus_R2`, with the Calderón-Zygmund and Schauder theory
  they use.
* `CurlInversion`: inverting the curl with compact support.
* `Uniqueness`: uniqueness in the Lipschitz class.
* `ReducedSystem`: the stage equation, its runs and comparison bounds, the flat interface, and the
  window bounds `LandingWindowsW`.
* `Num`: the interval certificates of the window bounds, with the generated certificate data in
  `Num/Cert`. The forced Euler proof reads them in `EulerBlowup.Num.Cert.FinalPrime`.
* `Layer`, `TowerData`, `TowerEstimates`, `Evolution`, `StageStep`, `Tower`,
  `SolutionConstruction`, `Fan` and `Frame`: one layer with its profiles, recipe, kinematics and
  time rates, the record of a tower with its schedule and thresholds, the analytic rows, the tower
  equation, and the parts of the stage step, of the gluing of stages and of the time regularity of
  the force that the ring tower of the forced Euler proof shares with the plane.

## Implementation notes

`AffineCore.StaircaseBlowupStatement` is stated with the definitions of `BoussinesqBlowup.Main` and
with the same record `Staircase`, so the first step only selects clauses. The second step holds for
every solution family of the statement (`BoussinesqBlowup.boussinesq_rescale`). The affine-core
proof uses no interval certificate, so neither does this theorem.

## References

* D. Córdoba and L. Martínez-Zoroa, *Finite time singularities of smooth solutions for the 2D
  incompressible porous media (IPM) equation with a smooth source*,
  [arXiv:2410.22920v3](https://arxiv.org/abs/2410.22920v3). Section 1.2, the ideas of the proof:
  layers of very different scales, each growing on the background of the one before (1.2.1), and
  local approximations of the velocity of an oscillating layer (1.2.2).
* D. Córdoba, A. Laín-Sanclemente and L. Martínez-Zoroa, *Finite-time singularity via multi-layer
  degenerate pendula for the 2D Boussinesq equation with uniform C^{1,√(4/3)-1-ε} ∩ L² force*,
  Adv. Math. 480 (2025), Part A, article 110480,
  [doi:10.1016/j.aim.2025.110480](https://doi.org/10.1016/j.aim.2025.110480). The Boussinesq
  construction of the same program, with a force of finite smoothness.
* L. Alpöge, T. Buckmaster and M. P. Coiculescu, *Extending the Córdoba–Martínez-Zoroa IPM blow-up
  to uniformly space-time smooth forcing*, [arXiv:2609.16470v1](https://arxiv.org/abs/2609.16470v1).
  Section 1.1, where Alpöge and Buckmaster announce the forced Boussinesq blowup and its Lean proof.
-/

public section

noncomputable section

namespace BoussinesqBlowup

/-- The body of the blowup statement at `κ = 1`, from the affine-core theorem
`AffineCore.StaircaseBlowupStatement.proof` at the amplitude `A₀ = 1` and the radial cutoff of the
admissible design `AffineCore.DesignParams.AdmissibleInhabited.designW_admissible`. Its time,
staircase, solution and forces are those of the affine-core theorem; the six clauses on the datum,
the common support ball, the Biot-Savart law, the pressure at the origin and the gradient bound for
all times near `T` are dropped. -/
theorem gradientBlowupAt_one_of_affineCore : GradientBlowupAt 1 := by
  obtain ⟨T, hT, S, θ, p, fθ, u, fu, h1, h2, h3, h4, h5, h6, -, -, h9, h10, -, -, -, h14, h15, -,
    h17, h18, h19⟩ :=
    AffineCore.StaircaseBlowupStatement.proof 1 le_rfl _
      AffineCore.DesignParams.AdmissibleInhabited.designW_admissible.chi0_cutoff
  exact ⟨T, hT, S, θ, p, fθ, u, fu, h1, h2, h3, h4, h5, h6, h9, h10, h14, h15, h17, h18, h19⟩

/-- The blowup theorem `GradientBlowup` for every buoyancy constant `κ > 0`, from the body at
`κ = 1` (`gradientBlowupAt_one_of_affineCore`) by the rescaling `boussinesq_rescale`. -/
theorem gradientBlowup_of_affineCore : GradientBlowup :=
  gradientBlowup_iff.2 fun κ hκ ↦
    boussinesq_rescale κ 1 hκ one_pos gradientBlowupAt_one_of_affineCore

end BoussinesqBlowup
