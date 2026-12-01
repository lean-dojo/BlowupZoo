/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP5
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP5

/-!
# The cross kernel against the frozen velocities at nodes `16` to `31` of panel `5`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 5 16 20001 0xba18958caeeed332

vel_cross_node residualKernel 5 17 20001 0x238f85f8c24cd4b1

vel_cross_node residualKernel 5 18 20001 0x7e662441f5511a66

vel_cross_node residualKernel 5 19 20001 0x50f1cf6ef1b09ea1

vel_cross_node residualKernel 5 20 20001 0xb881623641706966

vel_cross_node residualKernel 5 21 20001 0x2f16ca01ec7d27be

vel_cross_node residualKernel 5 22 20001 0xee9c1b517a2bdcfb

vel_cross_node residualKernel 5 23 20001 0x4ae332e13c1d197b

vel_cross_node residualKernel 5 24 20001 0x0af784186db853a0

vel_cross_node residualKernel 5 25 20001 0x0332b991a461d302

vel_cross_node residualKernel 5 26 20001 0x65603dbc7dffc295

vel_cross_node residualKernel 5 27 20001 0x884b058172903b4a

vel_cross_node residualKernel 5 28 20001 0x60ea4ba842e470f0

vel_cross_node residualKernel 5 29 20001 0xa543beef2f604ae1

vel_cross_node residualKernel 5 30 20001 0x32b33e6060388fc9

vel_cross_node residualKernel 5 31 20001 0xd30bfba05c894c07

end NavierStokes.Nonuniqueness.Ball
