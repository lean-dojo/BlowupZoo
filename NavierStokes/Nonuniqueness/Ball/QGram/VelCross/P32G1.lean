/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP32
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP32

/-!
# The cross kernel against the frozen velocities at nodes `16` to `31` of panel `32`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 32 16 20001 0xe61a546db7e8ca4f

vel_cross_node residualKernel 32 17 20001 0x4c1b0a3cc9415326

vel_cross_node residualKernel 32 18 20001 0x58381318eec80056

vel_cross_node residualKernel 32 19 20001 0xa65ff3907a449899

vel_cross_node residualKernel 32 20 20001 0x0a3f87e6ce151383

vel_cross_node residualKernel 32 21 20001 0x6b8bbed732623278

vel_cross_node residualKernel 32 22 20001 0x97c87796093e8760

vel_cross_node residualKernel 32 23 20001 0xab29dfec44a6b3a0

vel_cross_node residualKernel 32 24 20001 0xf5f932e01bf59a2e

vel_cross_node residualKernel 32 25 20001 0xe23e4680ef51c1a7

vel_cross_node residualKernel 32 26 20001 0x45b401b4b22d1598

vel_cross_node residualKernel 32 27 20001 0xcd36476184a17ee2

vel_cross_node residualKernel 32 28 20001 0x8536f7b3813c8b97

vel_cross_node residualKernel 32 29 20001 0x431bad3e7018aff3

vel_cross_node residualKernel 32 30 20001 0xaf556d914210beec

vel_cross_node residualKernel 32 31 20001 0x874469114a1bcddc

end NavierStokes.Nonuniqueness.Ball
