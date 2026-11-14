/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP25
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP25

/-!
# The cross kernel against the frozen velocities at nodes `16` to `23` of panel `25`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 25 16 20001 0x935be1cbed583e05

vel_cross_node residualKernel 25 17 20001 0xcba5a6e58a55bbe0

vel_cross_node residualKernel 25 18 20001 0x7dcac603bca5bf86

vel_cross_node residualKernel 25 19 20001 0x003e83b4742e114a

vel_cross_node residualKernel 25 20 20001 0xdc9d8f63d2eb70c4

vel_cross_node residualKernel 25 21 20001 0x85642053752e23c6

vel_cross_node residualKernel 25 22 20001 0xb50be94f9736fc02

vel_cross_node residualKernel 25 23 20001 0x89e5dee7da055fb4

end NavierStokes.Nonuniqueness.Ball
