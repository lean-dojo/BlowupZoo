/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP17
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP17

/-!
# The cross kernel against the frozen velocities at nodes `8` to `15` of panel `17`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 17 8 20001 0xcb98654cece12a44

vel_cross_node residualKernel 17 9 20001 0xffea1df71b93c5d6

vel_cross_node residualKernel 17 10 20001 0x56dfda7f33e1bad9

vel_cross_node residualKernel 17 11 20001 0x584d5d71d1abaf09

vel_cross_node residualKernel 17 12 20001 0x4da97c1289e958b0

vel_cross_node residualKernel 17 13 20001 0x2c4d13264b059ae4

vel_cross_node residualKernel 17 14 20001 0xc8799aa5b79d2514

vel_cross_node residualKernel 17 15 20001 0xb5ecf2efa0606c49

end NavierStokes.Nonuniqueness.Ball
