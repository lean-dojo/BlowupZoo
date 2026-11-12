/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP15
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP15

/-!
# The cross kernel against the frozen velocities at nodes `24` to `31` of panel `15`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 15 24 20001 0x4f330caf7e6233f3

vel_cross_node residualKernel 15 25 20001 0x3c2b618ffc239e5c

vel_cross_node residualKernel 15 26 20001 0x2d9161d18ad0b3c3

vel_cross_node residualKernel 15 27 20001 0x1e8307cda8199aef

vel_cross_node residualKernel 15 28 20001 0x6a0429e9ebcf90bb

vel_cross_node residualKernel 15 29 20001 0x9ee8ee45fd7eca7a

vel_cross_node residualKernel 15 30 20001 0x1e273dcde1b30a29

vel_cross_node residualKernel 15 31 20001 0xf8410cebe2d4e6a0

end NavierStokes.Nonuniqueness.Ball
