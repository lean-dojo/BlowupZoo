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
# The cross kernel against the frozen velocities at nodes `24` to `31` of panel `28`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 28 24 20001 0x293557cba88a292d

vel_cross_node residualKernel 28 25 20001 0x7c9bbac371477175

vel_cross_node residualKernel 28 26 20001 0xe9d23a9b96da5664

vel_cross_node residualKernel 28 27 20001 0xebc7cbfb7713f67e

vel_cross_node residualKernel 28 28 20001 0x3497fb9302d4bc46

vel_cross_node residualKernel 28 29 20001 0x1c57d7dc1b663b15

vel_cross_node residualKernel 28 30 20001 0x5620db06b2e6f41a

vel_cross_node residualKernel 28 31 20001 0x6d25369d7306b99a

end NavierStokes.Nonuniqueness.Ball
