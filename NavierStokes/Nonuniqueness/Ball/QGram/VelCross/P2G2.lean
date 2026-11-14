/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP2
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP2

/-!
# The cross kernel against the frozen velocities at nodes `16` to `23` of panel `2`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 2 16 20001 0x4d4ee8c996b8679b

vel_cross_node residualKernel 2 17 20001 0xba85bdae100d2b2c

vel_cross_node residualKernel 2 18 20001 0x9d01b6e4a2d14e3b

vel_cross_node residualKernel 2 19 20001 0xaac7df2121a0f602

vel_cross_node residualKernel 2 20 20001 0xbbb7204bd65fa611

vel_cross_node residualKernel 2 21 20001 0x8044a0b2eea67a25

vel_cross_node residualKernel 2 22 20001 0x7050c7d9a721f9c4

vel_cross_node residualKernel 2 23 20001 0x402b1eb1e980477c

end NavierStokes.Nonuniqueness.Ball
