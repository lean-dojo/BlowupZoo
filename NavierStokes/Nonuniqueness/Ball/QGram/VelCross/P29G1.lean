/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP29
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP29

/-!
# The cross kernel against the frozen velocities at nodes `16` to `31` of panel `29`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 29 16 20001 0x97e0571ddcd0ee76

vel_cross_node residualKernel 29 17 20001 0xc60752c521e09815

vel_cross_node residualKernel 29 18 20001 0x5b066703d488d473

vel_cross_node residualKernel 29 19 20001 0x6a4b7bd0d4ac1e18

vel_cross_node residualKernel 29 20 20001 0x585ac3d81c6cdd1c

vel_cross_node residualKernel 29 21 20001 0xa3e65c1fd5cbdaf2

vel_cross_node residualKernel 29 22 20001 0x86617c377e06105d

vel_cross_node residualKernel 29 23 20001 0x81ea383b3cd434f0

vel_cross_node residualKernel 29 24 20001 0x5acad5da95caa9ab

vel_cross_node residualKernel 29 25 20001 0xd54df05b8e915514

vel_cross_node residualKernel 29 26 20001 0xa5a4121c059abdba

vel_cross_node residualKernel 29 27 20001 0x5140b04cc6715aa7

vel_cross_node residualKernel 29 28 20001 0x0ad6a1d7f48bf144

vel_cross_node residualKernel 29 29 20001 0x946a0fdb9502c7d5

vel_cross_node residualKernel 29 30 20001 0xf0db00dae098f067

vel_cross_node residualKernel 29 31 20001 0xcd4192518af42512

end NavierStokes.Nonuniqueness.Ball
