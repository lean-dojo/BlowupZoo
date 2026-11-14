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
# The cross kernel against the frozen velocities at nodes `16` to `23` of panel `13`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 13 16 20001 0x2e13b9b313c4a1f3

vel_cross_node residualKernel 13 17 20001 0x60c5915c43ddff42

vel_cross_node residualKernel 13 18 20001 0x010e8bf86b61068f

vel_cross_node residualKernel 13 19 20001 0x86307eab8376c1e5

vel_cross_node residualKernel 13 20 20001 0x41dae6e2b0d47b8c

vel_cross_node residualKernel 13 21 20001 0x07a11db24cf1b728

vel_cross_node residualKernel 13 22 20001 0x7e6e47a807f875fd

vel_cross_node residualKernel 13 23 20001 0x88adfd81bfbfa2aa

end NavierStokes.Nonuniqueness.Ball
