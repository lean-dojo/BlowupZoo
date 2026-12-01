/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Design
import AffineCore.Skeleton
import AffineCore.Gauge
import AffineCore.Cascade
import AffineCore.Interface
public import AffineCore.Assembly

-- The copyright header ends with the notice that the file is modified from fluid_lean, which
-- Mathlib's header linter does not accept after the authors line.
set_option linter.style.header false

/-!
# Outline of the proof of Theorem 1

Theorem 1 gives, for every amplitude `A₀ ≥ 1` and every radial cutoff `χ₀`, a finite time `T` and
a classical solution of the forced Boussinesq system on `[0, T)` from the temperature
`AffineCore.thetaIn A₀ χ₀` and the fluid at rest, with smooth, compactly supported forces, whose
temperature gradient becomes unbounded as `t → T` while the temperature stays bounded, and which is
unique among solutions of the Lipschitz class with the same forces and data.
`AffineCore.StaircaseBlowupStatement` states it with an internal staircase of amplitudes, and
`AffineCore.StaircaseBlowupStatement.proof` proves it from the closing results of the six steps
below. `AffineCore.External.ForcedBoussinesqBlowup.proof` derives the statement of the challenge
from it.

## How it works

The solution is built in stages. After a first period in which a force swaps the initial
temperature for a profile that is linear near the origin, the base flow is a rigid rotation on a
small core with a linear temperature, and each stage adds a layer of higher frequency `N_m`. On the
core each layer is a plane wave on the affine background of the base and the earlier layers, so the
equations hold exactly there and reduce to an ordinary differential equation for the stage state:
the layer grows through the instability of the temperature gradient, is blended and steered, and
is kicked so that its vorticity amplitude lands at zero while it keeps the gradient it gained. Away
from the core each layer is corrected to an order that grows with the stage, so that its forces are
at most `N_m ^ (-1/2)` in more and more derivatives, and the forces of all layers add up to one
smooth force. Every constant that has to be large or small enough is a letter whose conditions are
listed and proved satisfiable.

## The steps

* Design (`AffineCore.Design`): the definitions in which the steps are stated, and the choice of
  the parameters. `AffineCore.DesignParams.DesignForInhabited.proof` gives a compatible design for
  every datum and `AffineCore.ProfileBounds.HoldsInhabited.proof` the bounds of its profiles; the
  closing result is `AffineCore.Design.closed`.
* Skeleton (`AffineCore.Skeleton`): the stage protocol runs without defaults for small `ε` and
  large `N₁`, and its readout has all the facts that the later steps use
  (`AffineCore.StageAnalysis.Statement.proof`); the closing result is `AffineCore.Skeleton.closed`.
* Gauge (`AffineCore.Gauge`): the time derivatives of the skeleton are bounded in the gauge `Π_m`
  at every stage (`AffineCore.TimeRegularity.Statement.proof`), with letters that exist
  (`AffineCore.TimeRegularity.LettersForInhabited.proof`); the closing result is
  `AffineCore.Gauge.closed`.
* Cascade (`AffineCore.Cascade`): every layer has the properties of the cascade lemma, among them
  exactness on the core and forces at most `N_m ^ (-1/2)`
  (`AffineCore.Cascade.CascadeLemmaClosed.proof`), with the structure of its levels and the choice
  of the derivative counts (`AffineCore.Cascade.LevelStructureStatement.proof`,
  `AffineCore.Cascade.MasterKIndependent.proof`, `AffineCore.Cascade.OrderChoiceStatement.proof`);
  the closing result is `AffineCore.Cascade.closed`.
* Interface (`AffineCore.Interface`): the hypotheses of the cascade follow from the bounds of the
  gauge step when `N₁` is large (`AffineCore.Interface.DeliveredHypsStatement.proof`), and `N₁` and
  the derivative counts can be chosen (`AffineCore.Interface.ThresholdExists.proof`,
  `AffineCore.Interface.OrderOfChoice.proof`); the closing result is `AffineCore.Interface.closed`.
* Assembly (`AffineCore.Assembly`): the base flow and the layers form the solution, with its data,
  class, forces, blowup and uniqueness (`AffineCore.Assembly.xClassBlowupStatement_of_steps`).

## Main results

* `AffineCore.StaircaseBlowupStatement.xClassBlowupStatement`: Theorem 1 with uniqueness in the
  class `AffineCore.Assembly.InXClass`, from the closing results of the steps.
* `AffineCore.StaircaseBlowupStatement.proof`: Theorem 1 with its internal staircase.

## Implementation notes

Each part of the argument is a proposition with a `.proof` theorem of its own. Proof modules
import the results they use when this respects the import order. The closing results of the
design, gauge and interface steps collect their closed proofs into tuples. The skeleton and
cascade closing results assemble the remaining dependencies explicitly, including the phase
estimates for the kick and ramp and the regularity, parity, support and force bounds of the layers.
`AffineCore.Assembly.xClassBlowupStatement_of_steps` takes the twelve results of the steps that
`StaircaseBlowupStatement.xClassBlowupStatement` passes to it, in the order of the argument, and
applies `AffineCore.Assembly.XClassBlowupOfPartsStatement.proof` to them and to the parts of the
assembly. The background toolkits are in `AffineCore/Framework/ODE` (comparison,
bootstrap and propagator bounds for ordinary differential equations),
`AffineCore/Framework/Numerics` and `AffineCore/Framework/Planar`.
`AffineCore.Statement.External` and `AffineCore.Proofs.External.Blowup` state and prove
Theorem 1 in the vocabulary of the challenge, and `AffineCore.Statement.Protocol.ODEDefs` holds the
definitions that `AffineCore/Framework/ODE/Solution.lean` uses.

## References

* D. Córdoba and L. Martínez-Zoroa, *Finite time singularities of smooth solutions for the 2D
  incompressible porous media (IPM) equation with a smooth source*,
  [arXiv:2410.22920v3](https://arxiv.org/abs/2410.22920v3).
  Layers at different scales, each growing through the instability that the earlier ones generate,
  with an approximation order that tends to infinity with the frequency.
* D. Córdoba, A. Laín-Sanclemente and L. Martínez-Zoroa, *Finite-time singularity via multi-layer
  degenerate pendula for the 2D Boussinesq equation with uniform C^{1,√(4/3)-1-ε} ∩ L² force*,
  Adv. Math. 480 (2025), Part A, article 110480,
  [doi:10.1016/j.aim.2025.110480](https://doi.org/10.1016/j.aim.2025.110480).
  The Boussinesq construction of the same program.
* L. Alpöge, T. Buckmaster and M. P. Coiculescu, *Extending the Córdoba–Martínez-Zoroa IPM blow-up
  to uniformly space-time smooth forcing*, [arXiv:2609.16470v1](https://arxiv.org/abs/2609.16470v1).
  Blowup for IPM on the torus with a force smooth in space and time.
-/

public section

namespace AffineCore

/-- `Assembly.XClassBlowupStatement`, Theorem 1 with uniqueness in the class `InXClass`, from the
closing results of the six steps in order. -/
theorem StaircaseBlowupStatement.xClassBlowupStatement : Assembly.XClassBlowupStatement := by
  obtain ⟨hDesign, hProfiles⟩ := Design.closed
  have hS := Skeleton.closed
  obtain ⟨hLet, hA⟩ := Gauge.closed
  obtain ⟨hCascade, hLevels, hMaster, hOrderChoice⟩ := Cascade.closed
  obtain ⟨hDelivered, hThreshold, hOrder⟩ := Interface.closed
  exact Assembly.xClassBlowupStatement_of_steps hDesign hProfiles hS hLet hA hCascade hLevels
    hMaster hOrderChoice hDelivered hThreshold hOrder

/-- Theorem 1 with its internal staircase, from `StaircaseBlowupStatement.xClassBlowupStatement` by
`Assembly.StaircaseBlowupOfXClassStatement.proof`. -/
theorem StaircaseBlowupStatement.proof : StaircaseBlowupStatement :=
  Assembly.StaircaseBlowupOfXClassStatement.proof StaircaseBlowupStatement.xClassBlowupStatement

end AffineCore
