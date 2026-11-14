/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP37
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP37

/-!
# The cross kernel against the frozen velocities at nodes `16` to `23` of panel `37`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 37 16 20001 0x8741c5988d8ba8f8

vel_cross_node residualKernel 37 17 20001 0x55f533a3adf50f9f

vel_cross_node residualKernel 37 18 20001 0x817d83bdb7a37359

vel_cross_node residualKernel 37 19 20001 0xcae031617a9c3578

vel_cross_node residualKernel 37 20 20001 0x864e0fc61de38bbe

vel_cross_node residualKernel 37 21 20001 0x3a4b2c1deba96a78

vel_cross_node residualKernel 37 22 20001 0x1236d8d57120efee

vel_cross_node residualKernel 37 23 20001 0x4071971459d24aab

end NavierStokes.Nonuniqueness.Ball
