/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP20
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP20

/-!
# The cross kernel against the frozen velocities at nodes `16` to `23` of panel `20`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 20 16 20001 0x98f08d10bef9d4a1

vel_cross_node residualKernel 20 17 20001 0x88323b36b1cb4e89

vel_cross_node residualKernel 20 18 20001 0x7ae96b65ba404d4e

vel_cross_node residualKernel 20 19 20001 0x1917a072f7ab997a

vel_cross_node residualKernel 20 20 20001 0xf14d724d8eb35458

vel_cross_node residualKernel 20 21 20001 0x42b0671fe4d73d09

vel_cross_node residualKernel 20 22 20001 0xba2125d9a4f12659

vel_cross_node residualKernel 20 23 20001 0x188391e163441a54

end NavierStokes.Nonuniqueness.Ball
