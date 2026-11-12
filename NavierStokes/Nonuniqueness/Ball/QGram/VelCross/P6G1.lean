/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP6
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP6

/-!
# The cross kernel against the frozen velocities at nodes `8` to `15` of panel `6`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 6 8 20001 0xe8fcb2d2801bf5d7

vel_cross_node residualKernel 6 9 20001 0xa25bfedc0eb05037

vel_cross_node residualKernel 6 10 20001 0x28b82cc96618c75d

vel_cross_node residualKernel 6 11 20001 0x31c44e7c7abd4587

vel_cross_node residualKernel 6 12 20001 0x773b1b75df5f9766

vel_cross_node residualKernel 6 13 20001 0xc00fb4ccb3125ca7

vel_cross_node residualKernel 6 14 20001 0xfa4399e7f3ea622c

vel_cross_node residualKernel 6 15 20001 0xd51a2d20f7245996

end NavierStokes.Nonuniqueness.Ball
