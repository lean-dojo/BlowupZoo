/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP32
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP32

/-!
# The cross kernel against the frozen velocities at nodes `24` to `31` of panel `32`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 32 24 20001 0xf5f932e01bf59a2e

vel_cross_node residualKernel 32 25 20001 0xe23e4680ef51c1a7

vel_cross_node residualKernel 32 26 20001 0x45b401b4b22d1598

vel_cross_node residualKernel 32 27 20001 0xcd36476184a17ee2

vel_cross_node residualKernel 32 28 20001 0x8536f7b3813c8b97

vel_cross_node residualKernel 32 29 20001 0x431bad3e7018aff3

vel_cross_node residualKernel 32 30 20001 0xaf556d914210beec

vel_cross_node residualKernel 32 31 20001 0x874469114a1bcddc

end NavierStokes.Nonuniqueness.Ball
