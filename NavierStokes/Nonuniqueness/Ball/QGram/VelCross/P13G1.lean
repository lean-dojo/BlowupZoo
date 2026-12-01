/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP13
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP13

/-!
# The cross kernel against the frozen velocities at nodes `16` to `31` of panel `13`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 13 16 20001 0x2e13b9b313c4a1f3

vel_cross_node residualKernel 13 17 20001 0x60c5915c43ddff42

vel_cross_node residualKernel 13 18 20001 0x010e8bf86b61068f

vel_cross_node residualKernel 13 19 20001 0x86307eab8376c1e5

vel_cross_node residualKernel 13 20 20001 0x41dae6e2b0d47b8c

vel_cross_node residualKernel 13 21 20001 0x07a11db24cf1b728

vel_cross_node residualKernel 13 22 20001 0x7e6e47a807f875fd

vel_cross_node residualKernel 13 23 20001 0x88adfd81bfbfa2aa

vel_cross_node residualKernel 13 24 20001 0xffdc15f793e56508

vel_cross_node residualKernel 13 25 20001 0x0249cb3990b2f1d0

vel_cross_node residualKernel 13 26 20001 0xbce55c626657ae33

vel_cross_node residualKernel 13 27 20001 0xd8dea5357ca868d4

vel_cross_node residualKernel 13 28 20001 0x4451eaff287aed8c

vel_cross_node residualKernel 13 29 20001 0x52cf5829b6547fe4

vel_cross_node residualKernel 13 30 20001 0x5b9a8345b0932ebd

vel_cross_node residualKernel 13 31 20001 0x1b1fd4c4a2a5ed54

end NavierStokes.Nonuniqueness.Ball
