/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP34
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP34

/-!
# The cross kernel against the frozen velocities at nodes `24` to `31` of panel `34`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 34 24 20001 0x0fb78602e9275ceb

vel_cross_node residualKernel 34 25 20001 0x5901d4b4e5d9e365

vel_cross_node residualKernel 34 26 20001 0x5b7fab289889e071

vel_cross_node residualKernel 34 27 20001 0x885f98d9834af7f7

vel_cross_node residualKernel 34 28 20001 0xf9867285407dd311

vel_cross_node residualKernel 34 29 20001 0x63c651701155166c

vel_cross_node residualKernel 34 30 20001 0x2bfedfcdfd2b862f

vel_cross_node residualKernel 34 31 20001 0x12e4c81013f94c81

end NavierStokes.Nonuniqueness.Ball
