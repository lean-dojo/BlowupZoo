/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP15
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP15

/-!
# The cross kernel against the frozen velocities at nodes `8` to `15` of panel `15`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 15 8 20001 0x02a8a5c5303d46a2

vel_cross_node residualKernel 15 9 20001 0x8cd72b565010beda

vel_cross_node residualKernel 15 10 20001 0x8faf20e92d359504

vel_cross_node residualKernel 15 11 20001 0x34993395a3746047

vel_cross_node residualKernel 15 12 20001 0x21cd787c24975c30

vel_cross_node residualKernel 15 13 20001 0x5efb4ba9169f4f54

vel_cross_node residualKernel 15 14 20001 0x70782914a1ca3759

vel_cross_node residualKernel 15 15 20001 0x5c2988656487f618

end NavierStokes.Nonuniqueness.Ball
