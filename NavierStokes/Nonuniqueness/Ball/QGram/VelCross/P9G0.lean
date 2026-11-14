/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP9
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP9

/-!
# The cross kernel against the frozen velocities at nodes `0` to `7` of panel `9`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 9 0 20001 0xf792bfdd08da17e0

vel_cross_node residualKernel 9 1 20001 0x798c3f287e3049f8

vel_cross_node residualKernel 9 2 20001 0xfaf5a39d7a7f7e5e

vel_cross_node residualKernel 9 3 20001 0x3da6b61f1d0a171e

vel_cross_node residualKernel 9 4 20001 0x0c587f368d61f6eb

vel_cross_node residualKernel 9 5 20001 0x149436d889e892a6

vel_cross_node residualKernel 9 6 20001 0x65c3d23752c78035

vel_cross_node residualKernel 9 7 20001 0xc586318f9a0cb16f

end NavierStokes.Nonuniqueness.Ball
