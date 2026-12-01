/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP38
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP38

/-!
# The cross kernel against the frozen velocities at nodes `16` to `31` of panel `38`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 38 16 20001 0xa61c1d2a4f226b96

vel_cross_node residualKernel 38 17 20001 0x50da35c7add5d3fc

vel_cross_node residualKernel 38 18 20001 0x9fc70c81de431afa

vel_cross_node residualKernel 38 19 20001 0x0937a9c0a580f1b3

vel_cross_node residualKernel 38 20 20001 0x116bf82ee89a179b

vel_cross_node residualKernel 38 21 20001 0x4b443248b19dfb23

vel_cross_node residualKernel 38 22 20001 0xa41a93c7e270cdb3

vel_cross_node residualKernel 38 23 20001 0x418475805b546385

vel_cross_node residualKernel 38 24 20001 0x38fa33b0fa973430

vel_cross_node residualKernel 38 25 20001 0x3704b7a1ba184693

vel_cross_node residualKernel 38 26 20001 0x6ffe11ba12a89e14

vel_cross_node residualKernel 38 27 20001 0x039b0589c9fa9e3e

vel_cross_node residualKernel 38 28 20001 0x51c8d632fc428c48

vel_cross_node residualKernel 38 29 20001 0x921a0abd4e46417f

vel_cross_node residualKernel 38 30 20001 0x45018c29f9dd0ce8

vel_cross_node residualKernel 38 31 20001 0x183ed0a98c6da5d9

end NavierStokes.Nonuniqueness.Ball
