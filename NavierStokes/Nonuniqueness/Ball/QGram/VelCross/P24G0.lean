/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP24
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP24

/-!
# The cross kernel against the frozen velocities at nodes `0` to `7` of panel `24`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 24 0 20001 0x83e599c101db7a02

vel_cross_node residualKernel 24 1 20001 0xf3ca3401456b62d7

vel_cross_node residualKernel 24 2 20001 0x06e5df0e5adf036d

vel_cross_node residualKernel 24 3 20001 0x1c15d6b9b74586b2

vel_cross_node residualKernel 24 4 20001 0x5133a98befa62449

vel_cross_node residualKernel 24 5 20001 0xa00d90af4efc9677

vel_cross_node residualKernel 24 6 20001 0xc10b956990e02fe6

vel_cross_node residualKernel 24 7 20001 0x7d68f61689e1da9b

end NavierStokes.Nonuniqueness.Ball
