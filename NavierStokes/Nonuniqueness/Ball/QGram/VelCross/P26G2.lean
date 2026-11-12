/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP26
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP26

/-!
# The cross kernel against the frozen velocities at nodes `16` to `23` of panel `26`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 26 16 20001 0x2b977deb73e2e5dc

vel_cross_node residualKernel 26 17 20001 0xd9b77ed3f294a64c

vel_cross_node residualKernel 26 18 20001 0x10c9d09daa14cc0e

vel_cross_node residualKernel 26 19 20001 0x20f021d4be5ceb17

vel_cross_node residualKernel 26 20 20001 0x3730b2b5afaeae63

vel_cross_node residualKernel 26 21 20001 0x0176610501e59318

vel_cross_node residualKernel 26 22 20001 0xba28e99d907e4226

vel_cross_node residualKernel 26 23 20001 0x33ff8f9e23cea296

end NavierStokes.Nonuniqueness.Ball
