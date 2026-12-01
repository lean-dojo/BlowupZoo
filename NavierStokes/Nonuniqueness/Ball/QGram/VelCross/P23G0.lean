/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP23
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP23

/-!
# The cross kernel against the frozen velocities at nodes `0` to `15` of panel `23`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 23 0 20001 0x9b93d346bcf6c82a

vel_cross_node residualKernel 23 1 20001 0x022e47fd4308cf70

vel_cross_node residualKernel 23 2 20001 0x5891f93b8e81237c

vel_cross_node residualKernel 23 3 20001 0x0af5d49d1abd9b09

vel_cross_node residualKernel 23 4 20001 0x51cd0b9507c36fb0

vel_cross_node residualKernel 23 5 20001 0x063579a14827a3fc

vel_cross_node residualKernel 23 6 20001 0xff520d74a4b0a863

vel_cross_node residualKernel 23 7 20001 0x81e2de939ba5a66c

vel_cross_node residualKernel 23 8 20001 0x98ca09a9b8fd26af

vel_cross_node residualKernel 23 9 20001 0xbdae081f59ea8111

vel_cross_node residualKernel 23 10 20001 0x3fc0ac4aea8db686

vel_cross_node residualKernel 23 11 20001 0xb8fad9b5785c7616

vel_cross_node residualKernel 23 12 20001 0xb9db724e6e58a37f

vel_cross_node residualKernel 23 13 20001 0x14f57361daadea1d

vel_cross_node residualKernel 23 14 20001 0x8c355a11b970be00

vel_cross_node residualKernel 23 15 20001 0xc9c86d75d995f8d1

end NavierStokes.Nonuniqueness.Ball
