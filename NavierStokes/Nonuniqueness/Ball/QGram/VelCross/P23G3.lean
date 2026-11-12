/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP23
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP23

/-!
# The cross kernel against the frozen velocities at nodes `24` to `31` of panel `23`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 23 24 20001 0x65e8831dfb1f45fa

vel_cross_node residualKernel 23 25 20001 0xfece336942be6156

vel_cross_node residualKernel 23 26 20001 0xb0e10c80cb235727

vel_cross_node residualKernel 23 27 20001 0x2442d50e498d601f

vel_cross_node residualKernel 23 28 20001 0xba0bcade07f30578

vel_cross_node residualKernel 23 29 20001 0x5a19de2e29a1640b

vel_cross_node residualKernel 23 30 20001 0x507fb8f6da911505

vel_cross_node residualKernel 23 31 20001 0x69998c0b733048fd

end NavierStokes.Nonuniqueness.Ball
