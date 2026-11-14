/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP21
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP21

/-!
# The cross kernel against the frozen velocities at nodes `0` to `7` of panel `21`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 21 0 20001 0x3c856e1a81982351

vel_cross_node residualKernel 21 1 20001 0xd9d3c458ea5a7e19

vel_cross_node residualKernel 21 2 20001 0x5136011d76de74d2

vel_cross_node residualKernel 21 3 20001 0x8855a98ae044effa

vel_cross_node residualKernel 21 4 20001 0x67e1f63f8dcf4cdb

vel_cross_node residualKernel 21 5 20001 0x2c381b51a039a927

vel_cross_node residualKernel 21 6 20001 0x3901175024658ba2

vel_cross_node residualKernel 21 7 20001 0x485f536cede0c68c

end NavierStokes.Nonuniqueness.Ball
