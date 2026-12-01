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
# The cross kernel against the frozen velocities at nodes `0` to `15` of panel `5`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 5 0 20001 0xd7735fee759c8403

vel_cross_node residualKernel 5 1 20001 0x6f648133be95e9d8

vel_cross_node residualKernel 5 2 20001 0xe7c910dc945fec14

vel_cross_node residualKernel 5 3 20001 0x35fafe535b4356fb

vel_cross_node residualKernel 5 4 20001 0xfa4f499637265150

vel_cross_node residualKernel 5 5 20001 0x460e5d272b550d60

vel_cross_node residualKernel 5 6 20001 0x369bbdb1612d54d5

vel_cross_node residualKernel 5 7 20001 0xb2e64d4dcdaa4f95

vel_cross_node residualKernel 5 8 20001 0x066ea571c093aeea

vel_cross_node residualKernel 5 9 20001 0x89c032cab083e4ab

vel_cross_node residualKernel 5 10 20001 0x25b4e336c3df738a

vel_cross_node residualKernel 5 11 20001 0x46f51642a2d78428

vel_cross_node residualKernel 5 12 20001 0xfc0517b2802506a3

vel_cross_node residualKernel 5 13 20001 0x1e61ed18de326761

vel_cross_node residualKernel 5 14 20001 0xa09674063ef6aff6

vel_cross_node residualKernel 5 15 20001 0x47b6b3b7991ccb49

end NavierStokes.Nonuniqueness.Ball
