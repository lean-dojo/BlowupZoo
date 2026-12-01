/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP23
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP23

/-!
# The cross kernel against the frozen velocities at nodes `16` to `31` of panel `23`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 23 16 20001 0x71840281dea1b7f3

vel_cross_node residualKernel 23 17 20001 0xe5e8ea2c23253507

vel_cross_node residualKernel 23 18 20001 0x812dc2f0d1ac7eb3

vel_cross_node residualKernel 23 19 20001 0xe6c901c6ffbe295b

vel_cross_node residualKernel 23 20 20001 0x08a9b79d0dd0104f

vel_cross_node residualKernel 23 21 20001 0xaf19832cf024b1e0

vel_cross_node residualKernel 23 22 20001 0xfbc4398ac7401b84

vel_cross_node residualKernel 23 23 20001 0xd7c57feda3440e38

vel_cross_node residualKernel 23 24 20001 0x65e8831dfb1f45fa

vel_cross_node residualKernel 23 25 20001 0xfece336942be6156

vel_cross_node residualKernel 23 26 20001 0xb0e10c80cb235727

vel_cross_node residualKernel 23 27 20001 0x2442d50e498d601f

vel_cross_node residualKernel 23 28 20001 0xba0bcade07f30578

vel_cross_node residualKernel 23 29 20001 0x5a19de2e29a1640b

vel_cross_node residualKernel 23 30 20001 0x507fb8f6da911505

vel_cross_node residualKernel 23 31 20001 0x69998c0b733048fd

end NavierStokes.Nonuniqueness.Ball
