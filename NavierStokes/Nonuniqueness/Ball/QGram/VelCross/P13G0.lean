/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP13
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP13

/-!
# The cross kernel against the frozen velocities at nodes `0` to `7` of panel `13`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 13 0 20001 0xa6f7c4ebff7239e0

vel_cross_node residualKernel 13 1 20001 0xb867d7769484c5cd

vel_cross_node residualKernel 13 2 20001 0x10945180d229906b

vel_cross_node residualKernel 13 3 20001 0x72a8f7273c46eee1

vel_cross_node residualKernel 13 4 20001 0x9c97cda29de38719

vel_cross_node residualKernel 13 5 20001 0xa4b87bfc3da43e10

vel_cross_node residualKernel 13 6 20001 0x163e7fc2e8db4024

vel_cross_node residualKernel 13 7 20001 0x4b84f3339d3b2469

end NavierStokes.Nonuniqueness.Ball
