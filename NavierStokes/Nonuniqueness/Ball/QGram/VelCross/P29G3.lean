/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP29
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP29

/-!
# The cross kernel against the frozen velocities at nodes `24` to `31` of panel `29`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 29 24 20001 0x5acad5da95caa9ab

vel_cross_node residualKernel 29 25 20001 0xd54df05b8e915514

vel_cross_node residualKernel 29 26 20001 0xa5a4121c059abdba

vel_cross_node residualKernel 29 27 20001 0x5140b04cc6715aa7

vel_cross_node residualKernel 29 28 20001 0x0ad6a1d7f48bf144

vel_cross_node residualKernel 29 29 20001 0x946a0fdb9502c7d5

vel_cross_node residualKernel 29 30 20001 0xf0db00dae098f067

vel_cross_node residualKernel 29 31 20001 0xcd4192518af42512

end NavierStokes.Nonuniqueness.Ball
