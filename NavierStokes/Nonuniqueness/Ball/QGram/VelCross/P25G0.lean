/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP25
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP25

/-!
# The cross kernel against the frozen velocities at nodes `0` to `7` of panel `25`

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

end NavierStokes.Nonuniqueness.Ball
