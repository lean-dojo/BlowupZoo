/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP7
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP7

/-!
# The cross kernel against the frozen velocities at nodes `16` to `23` of panel `7`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 7 16 20001 0xc2850628b28ebc13

vel_cross_node residualKernel 7 17 20001 0x03de4a54b8e94b93

vel_cross_node residualKernel 7 18 20001 0x3d4100d677e82bc7

vel_cross_node residualKernel 7 19 20001 0xbda37b29eb4600cf

vel_cross_node residualKernel 7 20 20001 0x9f89db61964e9d8d

vel_cross_node residualKernel 7 21 20001 0x9092f629105e279e

vel_cross_node residualKernel 7 22 20001 0x728373af75818c33

vel_cross_node residualKernel 7 23 20001 0xd625abd4fcfcb76c

end NavierStokes.Nonuniqueness.Ball
