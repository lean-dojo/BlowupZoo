/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP1
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP1

/-!
# The cross kernel against the frozen velocities at nodes `0` to `15` of panel `1`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 1 0 20001 0x9db17a6c2a81ea07

vel_cross_node residualKernel 1 1 20001 0xd4de8cb4119779f6

vel_cross_node residualKernel 1 2 20001 0x59cfa30d75dd412d

vel_cross_node residualKernel 1 3 20001 0x1f5bc5bc83d7a4cb

vel_cross_node residualKernel 1 4 20001 0x7778cc29f869e82e

vel_cross_node residualKernel 1 5 20001 0xc24a05dcb6aa7129

vel_cross_node residualKernel 1 6 20001 0x4ae2ea8238fe9234

vel_cross_node residualKernel 1 7 20001 0x9bf7f046606e65fb

vel_cross_node residualKernel 1 8 20001 0x4b8adaeecabbd977

vel_cross_node residualKernel 1 9 20001 0xed40fd03882263dc

vel_cross_node residualKernel 1 10 20001 0x1adc450cd9a8e59f

vel_cross_node residualKernel 1 11 20001 0xa38410ba03a0138c

vel_cross_node residualKernel 1 12 20001 0x6be382ea02aba402

vel_cross_node residualKernel 1 13 20001 0x1b1cea6dfd5ef11c

vel_cross_node residualKernel 1 14 20001 0x036e2bf8fd8e7b14

vel_cross_node residualKernel 1 15 20001 0x63de861f80248a5d

end NavierStokes.Nonuniqueness.Ball
