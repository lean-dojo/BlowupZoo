/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP1
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP1

/-!
# The cross kernel against the frozen velocities at nodes `16` to `23` of panel `1`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 1 16 20001 0x1b6ae0f1689df215

vel_cross_node residualKernel 1 17 20001 0x2d0189333c22f621

vel_cross_node residualKernel 1 18 20001 0x5ca00eccad0f58a9

vel_cross_node residualKernel 1 19 20001 0x7b6c25fe8ef6e884

vel_cross_node residualKernel 1 20 20001 0xe455c363c98d025b

vel_cross_node residualKernel 1 21 20001 0x385567c84e84289e

vel_cross_node residualKernel 1 22 20001 0xab11a150b5f6543f

vel_cross_node residualKernel 1 23 20001 0xba36901e7922043f

end NavierStokes.Nonuniqueness.Ball
