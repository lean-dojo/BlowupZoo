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
# The cross kernel against the frozen velocities at nodes `8` to `15` of panel `13`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 13 8 20001 0xa14c15dad65d3386

vel_cross_node residualKernel 13 9 20001 0x95a75e55d08161d1

vel_cross_node residualKernel 13 10 20001 0x6966c4ca003a2b04

vel_cross_node residualKernel 13 11 20001 0xeff18b7f24af9618

vel_cross_node residualKernel 13 12 20001 0x7eb74e403a5c7da9

vel_cross_node residualKernel 13 13 20001 0xc524ea0ec99a07b6

vel_cross_node residualKernel 13 14 20001 0x21adf6c3d45a5a27

vel_cross_node residualKernel 13 15 20001 0x61703d764b00abc5

end NavierStokes.Nonuniqueness.Ball
