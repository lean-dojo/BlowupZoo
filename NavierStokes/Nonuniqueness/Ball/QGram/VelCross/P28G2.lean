/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP28
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP28

/-!
# The cross kernel against the frozen velocities at nodes `16` to `23` of panel `28`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 28 16 20001 0x3e9a1235b8881102

vel_cross_node residualKernel 28 17 20001 0x5fece4b71cda2962

vel_cross_node residualKernel 28 18 20001 0x3ebb43ce2b65d385

vel_cross_node residualKernel 28 19 20001 0x19e9567dc5e5773d

vel_cross_node residualKernel 28 20 20001 0xe921bbfb685073d2

vel_cross_node residualKernel 28 21 20001 0x62a0649135b457c4

vel_cross_node residualKernel 28 22 20001 0xebbe976d3ee1c028

vel_cross_node residualKernel 28 23 20001 0x64420ca986cb1fc7

end NavierStokes.Nonuniqueness.Ball
