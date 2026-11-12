/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP36
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP36

/-!
# The cross kernel against the frozen velocities at nodes `16` to `23` of panel `36`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 36 16 20001 0x5648503040232f51

vel_cross_node residualKernel 36 17 20001 0x9d36c9866383da1c

vel_cross_node residualKernel 36 18 20001 0xb950bd1e257a0c8f

vel_cross_node residualKernel 36 19 20001 0x21d125ee787c2663

vel_cross_node residualKernel 36 20 20001 0xa67f552eee84ef67

vel_cross_node residualKernel 36 21 20001 0x6636364c87088845

vel_cross_node residualKernel 36 22 20001 0xfc6bc10e16062e00

vel_cross_node residualKernel 36 23 20001 0x1a4ce655a6c8a224

end NavierStokes.Nonuniqueness.Ball
