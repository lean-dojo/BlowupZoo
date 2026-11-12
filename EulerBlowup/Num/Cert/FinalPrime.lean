/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import EulerBlowup.Outline
import BoussinesqBlowup.Num.Final
import BoussinesqBlowup.Num.Cert.DAll

/-!
# The ring theorem from the dressed certificates

We assemble the landing windows `LandingWindowsW` from the dressed cell certificate
(`landingWindowsW_cert`) and feed them to the three-dimensional construction to prove
`Theorem01primeStatement'` (`theorem01prime`). Book chapter 15, "Only dressed certificates",
explains why the ring needs no exact-equation windows.

## Main results

* `landingWindowsW_cert`: the dressed landing windows, from the kernel-checked certificates.
* `theorem01prime`: the ring theorem `Theorem01primeStatement'` at every radius, with no
  hypotheses left.

## How it works

The construction is Alpöge and Buckmaster's. It continues the program of Córdoba and
Martínez-Zoroa, in which layers at successively finer scales each grow on the background of the
ones before. The flow is an axisymmetric ring with swirl. Its angular momentum `Γ = r u_φ` is
transported by the flow and drives the meridional vorticity through `∂_z(Γ²) / r³`, so on a strong
background swirl it plays the temperature of the Boussinesq system, and we build the ring tower
in the meridional half-plane with the planar machinery of `BoussinesqBlowup`. Every ring effect,
from the stretching to the drift of the nodes, lands in the dressing of the one planar reduced
ODE, so the dressed landing windows are the only numerical input, and
`Ring.SolutionConstruction.ringDesignExists` turns them into a ring design at every radius
`r₀ ≥ 4`. `Ring3D.theorem01prime_of_design'` in `EulerBlowup.Outline` lifts the design to space:
the velocity is the
Biot–Savart velocity of the lifted vorticity plus the swirl, the force exists because the
vorticity residual has zero moment, and the pressure comes from a Poincaré lemma. The vorticity
readout makes `∫ ‖ω‖_∞ dt`, the quantity of the Beale–Kato–Majda criterion, diverge; we prove
this directly from the stage bounds (`bkm_ring`, `Ring3D.readout_bkm3`), without their theorem.
Uniqueness in the Lipschitz class is an energy estimate in which the pressure drops out
(`Ring3D.uniqueness_lipschitz3`).

## Implementation notes

What the Lean proof organises in its own way is the reuse of the plane. The ring trees under
`EulerBlowup.Ring` mirror the planar trees of `BoussinesqBlowup` and import them heavily. Their
base stage runs in an additive dressing box instead of the exact reduced equation, which is why
the dressed certificate `BoussinesqBlowup.Num.Cert.DAll` suffices. The lift to space is a set of
exact identities (`curl3_lift`, `div3_lift`, `angMom_lift`) with no estimate. The tower needs a
core of radius at least 1 and at most a quarter of the ring radius, so we build the flow for
`r₀ ≥ 4` and reach the smaller radii by the scaling of the Euler equations
(`Ring3D.statementAt_rescale`). Potential theory in `R^3` is proved in Lean
(`Ring3D.Lit3.potential_theory_R3`), and the planar facts come from `BoussinesqBlowup.Lit`
(`Lit.bogovskii_annulus_R2`, `Lit.potential_theory_R2`).

Mathlib is used throughout. LeanPDE supplies the partial derivatives and their calculus, the
integration by parts against test functions behind `Ring3D.Lit3.potential_theory_R3`, and the
pressure lemma `IncompressibleFlow.hasGradientAt_normalizedPressure` behind
`Ring3D.gradient_of_curl_free3_param`. From SymLean come the `cas` tactic, which closes many
routine goals, and the `cega` tactic, which proves many of the inequalities between explicit
constants. The code is adapted from fluid_lean (https://github.com/tristanbuckmaster/fluid_lean)
by Alpöge and Buckmaster.

## References

* D. Córdoba and L. Martínez-Zoroa, *Blow-up for the incompressible 3D-Euler equations with uniform
  C^{1,1/2-ε} ∩ L² force*, [arXiv:2309.08495v1](https://arxiv.org/abs/2309.08495v1).
  Theorem 1.1, forced Euler blowup in `R^3` with `∫₀ᵗ ‖∇u‖_∞ ds → ∞`, and Section 1.2, the ideas
  of the proof: a big scale layer makes the flow hyperbolic at the origin, a small scale layer
  grows on it, and the gluing is repeated infinitely often.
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
  Section 1.1, where Alpöge and Buckmaster announce the forced Euler blowup within axisymmetric
  flows with swirl, with a force that stays smooth up to the singular time, and its Lean proof.
* J. T. Beale, T. Kato and A. Majda, *Remarks on the breakdown of smooth solutions for the 3-D Euler
  equations*, Comm. Math. Phys. 94 (1984), no. 1, 61–66,
  [doi:10.1007/BF01212349](https://doi.org/10.1007/BF01212349). The criterion that the maximum
  norm of the vorticity controls the breakdown of smooth solutions; the proof here does not use it.
-/

public section

open BoussinesqBlowup.Num

namespace EulerBlowup.Num.Cert
open BoussinesqBlowup BoussinesqBlowup.Num BoussinesqBlowup.Num.Cert

/-- The landing windows the ring tower needs, proved by the kernel-checked dressed cell
certificate `dSubBoxes` against the sound table `hTab`. -/
theorem landingWindowsW_cert : LandingWindowsW :=
  landingWindowsW_of_dcerts hTab hTab_sound dSubBoxes dSubBoxes_ok dSubBoxes_cover

/-- The strengthened Euler blowup theorem `Theorem01primeStatement'` for every ring radius, with no
hypotheses left: the certified windows `landingWindowsW_cert` fed to `Ring3D.theorem01prime`. -/
theorem theorem01prime : EulerBlowup.Ring.Theorem01primeStatement' :=
  EulerBlowup.Ring3D.theorem01prime landingWindowsW_cert

end EulerBlowup.Num.Cert
