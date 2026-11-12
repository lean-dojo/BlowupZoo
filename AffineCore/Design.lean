/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Proofs.DesignParams.DesignForInhabited
public import AffineCore.Design.Proofs.ProfileBounds.HoldsInhabited
import AffineCore.Design.Statement.Planar
import AffineCore.Design.Statement.Protocol.CurveReadout
import AffineCore.Design.Statement.Protocol.Instance
import AffineCore.Design.Statement.ScheduleFacts

/-!
# Design: the parameters of the construction and the statements

The first step holds the definitions in which every later step is stated and shows that the
parameters of the construction can be chosen. The definitions are the stage protocol
(`AffineCore.Protocol.readout` is its readout), the design letters and the schedule, the windows
`AffineCore.LemmaSWindows`, the profiles and their bounds, the two scales and the nested cores, the
function classes and operators of the cascade, the planar residuals and the initial datum
`AffineCore.thetaIn`.

## Main results

* `AffineCore.DesignParams.DesignForInhabited.proof`: for every amplitude `A₀ ≥ 1` and every
  radial cutoff `χ₀` there is an admissible design with that amplitude and cutoff, together with
  valid windows compatible with it.
* `AffineCore.ProfileBounds.HoldsInhabited.proof`: every admissible design has profile bounds that
  hold.
* `AffineCore.Design.closed`: the two results together.

## How it works

`AffineCore.DesignParams.AdmissibleInhabited.proof` and
`AffineCore.DesignParams.CompatibleInhabited.proof` give one admissible design and windows
compatible with it, and `DesignForInhabited.proof` rescales them to the given amplitude and cutoff.
The bounds of `HoldsInhabited.proof` are finite because each profile is continuous and has compact
support or is periodic.

## What the later steps use

Every later step is stated with the definitions of this step. `AffineCore.Assembly` uses the two
results to choose a design for the given datum.
-/

public section

namespace AffineCore

/-- The closing result of the design step: a compatible design exists for every datum, and the
profile bounds of every admissible design hold. -/
theorem Design.closed : DesignParams.DesignForInhabited ∧ ProfileBounds.HoldsInhabited :=
  ⟨DesignParams.DesignForInhabited.proof, ProfileBounds.HoldsInhabited.proof⟩

end AffineCore
