/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP25
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP25

/-!
# The cross kernel against the frozen velocities at nodes `0` to `15` of panel `25`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 25 0 20001 0x01e6fd4dc5500370

vel_cross_node residualKernel 25 1 20001 0x280e12453a551946

vel_cross_node residualKernel 25 2 20001 0x479fb8ab51f12e45

vel_cross_node residualKernel 25 3 20001 0x2b06351ad9986d7c

vel_cross_node residualKernel 25 4 20001 0xf9c96d8a5cd4b9ed

vel_cross_node residualKernel 25 5 20001 0x2aa562c900ea4b0c

vel_cross_node residualKernel 25 6 20001 0xd438c176693cdbf2

vel_cross_node residualKernel 25 7 20001 0xcf78651ac0947af8

vel_cross_node residualKernel 25 8 20001 0x3257beb9a190804f

vel_cross_node residualKernel 25 9 20001 0xf7ec188940f44d13

vel_cross_node residualKernel 25 10 20001 0xba73885b8b1149a8

vel_cross_node residualKernel 25 11 20001 0xe418817d8ffa2fac

vel_cross_node residualKernel 25 12 20001 0xa0670d4fb8a6594d

vel_cross_node residualKernel 25 13 20001 0xe2bd49a4b54c08b0

vel_cross_node residualKernel 25 14 20001 0xb25f450ca5af0b38

vel_cross_node residualKernel 25 15 20001 0x13e250400728ddbd

end NavierStokes.Nonuniqueness.Ball
