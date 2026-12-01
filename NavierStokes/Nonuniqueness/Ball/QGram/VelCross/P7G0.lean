/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP7
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP7

/-!
# The cross kernel against the frozen velocities at nodes `0` to `15` of panel `7`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 7 0 20001 0xbd0a688ae1bf81d6

vel_cross_node residualKernel 7 1 20001 0xcfee6b96841c4903

vel_cross_node residualKernel 7 2 20001 0x677958f9d0e58abd

vel_cross_node residualKernel 7 3 20001 0xe45b650aaefd589a

vel_cross_node residualKernel 7 4 20001 0x4955ec824589964f

vel_cross_node residualKernel 7 5 20001 0x23c68d28c0d70593

vel_cross_node residualKernel 7 6 20001 0xe0479a1ab1acd06b

vel_cross_node residualKernel 7 7 20001 0x486eaa495696675b

vel_cross_node residualKernel 7 8 20001 0xa3ab87ca8b953432

vel_cross_node residualKernel 7 9 20001 0x9a5d81db9fa56f86

vel_cross_node residualKernel 7 10 20001 0x63afad6c500a6afd

vel_cross_node residualKernel 7 11 20001 0x83467aaef9af4b87

vel_cross_node residualKernel 7 12 20001 0xec1ada1ff9091ce4

vel_cross_node residualKernel 7 13 20001 0x853d707bf315fe5a

vel_cross_node residualKernel 7 14 20001 0xef765971682d43bd

vel_cross_node residualKernel 7 15 20001 0x9de59e7987f703d5

end NavierStokes.Nonuniqueness.Ball
