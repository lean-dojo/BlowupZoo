/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP19
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP19

/-!
# The cross kernel against the frozen velocities at nodes `0` to `15` of panel `19`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 19 0 20001 0x3c8d01a992205173

vel_cross_node residualKernel 19 1 20001 0xe51aba7b1108dedf

vel_cross_node residualKernel 19 2 20001 0xc08a6340cd6cd758

vel_cross_node residualKernel 19 3 20001 0x3f21ced7a6abe1d1

vel_cross_node residualKernel 19 4 20001 0xd243e021d81a4030

vel_cross_node residualKernel 19 5 20001 0x652e28ad21d65b37

vel_cross_node residualKernel 19 6 20001 0xf07665b34037a408

vel_cross_node residualKernel 19 7 20001 0x0ebb4420d45a661b

vel_cross_node residualKernel 19 8 20001 0x8bb64c0837c65c09

vel_cross_node residualKernel 19 9 20001 0x2e493d29a1220572

vel_cross_node residualKernel 19 10 20001 0x597d6e786963dd10

vel_cross_node residualKernel 19 11 20001 0xae68a9aa6818b6fa

vel_cross_node residualKernel 19 12 20001 0x3803aa525c0eb9a2

vel_cross_node residualKernel 19 13 20001 0x4fc682ba7caaae46

vel_cross_node residualKernel 19 14 20001 0xb4a12881676ff09b

vel_cross_node residualKernel 19 15 20001 0x37d7fc0a04b669be

end NavierStokes.Nonuniqueness.Ball
