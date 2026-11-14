/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP4
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP4

/-!
# The cross kernel against the frozen velocities at nodes `0` to `7` of panel `4`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 4 0 20001 0x7bd70fbf8bfd6356

vel_cross_node residualKernel 4 1 20001 0x7de66dc549f18b04

vel_cross_node residualKernel 4 2 20001 0x15ec098b61136fc5

vel_cross_node residualKernel 4 3 20001 0x3a6931bb4b94f11f

vel_cross_node residualKernel 4 4 20001 0xb5abdcddf8e9b618

vel_cross_node residualKernel 4 5 20001 0x3aa6453205f710b9

vel_cross_node residualKernel 4 6 20001 0xff387ce14b74e0b1

vel_cross_node residualKernel 4 7 20001 0x60791058b7c5830c

end NavierStokes.Nonuniqueness.Ball
