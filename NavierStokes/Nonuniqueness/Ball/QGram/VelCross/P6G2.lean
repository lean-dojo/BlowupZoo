/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP6
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP6

/-!
# The cross kernel against the frozen velocities at nodes `16` to `23` of panel `6`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 6 16 20001 0x840f8b264402b275

vel_cross_node residualKernel 6 17 20001 0x4fa78424d1a8ce75

vel_cross_node residualKernel 6 18 20001 0x47567508beeb2b42

vel_cross_node residualKernel 6 19 20001 0x76c75d0daf12329a

vel_cross_node residualKernel 6 20 20001 0x62f19c7a867ab5b8

vel_cross_node residualKernel 6 21 20001 0x3f982573059224f6

vel_cross_node residualKernel 6 22 20001 0xd8cc0da4cbd1bab2

vel_cross_node residualKernel 6 23 20001 0xfd93bcc4258749d7

end NavierStokes.Nonuniqueness.Ball
