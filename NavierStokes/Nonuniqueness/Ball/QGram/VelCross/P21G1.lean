/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP21
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP21

/-!
# The cross kernel against the frozen velocities at nodes `16` to `31` of panel `21`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 21 16 20001 0x552e41ec3a140438

vel_cross_node residualKernel 21 17 20001 0x37b085de0b97c39f

vel_cross_node residualKernel 21 18 20001 0xfe71b932fda10cd6

vel_cross_node residualKernel 21 19 20001 0x89f1144a472588c8

vel_cross_node residualKernel 21 20 20001 0x9d1344455eba5494

vel_cross_node residualKernel 21 21 20001 0x816d595309056795

vel_cross_node residualKernel 21 22 20001 0x0549cecd0678642c

vel_cross_node residualKernel 21 23 20001 0x14a451e85557dd80

vel_cross_node residualKernel 21 24 20001 0x8cc2231abd8efa4f

vel_cross_node residualKernel 21 25 20001 0x7e173edb8ef67eae

vel_cross_node residualKernel 21 26 20001 0x0f21066661194e32

vel_cross_node residualKernel 21 27 20001 0x36802e25fe60cb37

vel_cross_node residualKernel 21 28 20001 0x0d0b4f03e11e0073

vel_cross_node residualKernel 21 29 20001 0x3f8df2cba81fde94

vel_cross_node residualKernel 21 30 20001 0x220f8304defa4ea3

vel_cross_node residualKernel 21 31 20001 0xb07fd9b8a0db507d

end NavierStokes.Nonuniqueness.Ball
