/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP36
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP36

/-!
# The cross kernel against the frozen velocities at nodes `0` to `7` of panel `36`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 36 0 20001 0xde5e2d0c502ee912

vel_cross_node residualKernel 36 1 20001 0xee1ff6a4d063291d

vel_cross_node residualKernel 36 2 20001 0x213bbdda4eb5f342

vel_cross_node residualKernel 36 3 20001 0x722d5f7de4b84ae5

vel_cross_node residualKernel 36 4 20001 0x6e514fc8efbc82fe

vel_cross_node residualKernel 36 5 20001 0xb05d649f060c1599

vel_cross_node residualKernel 36 6 20001 0x04f4cbb69b738f0b

vel_cross_node residualKernel 36 7 20001 0xadb73cef41d7385f

end NavierStokes.Nonuniqueness.Ball
