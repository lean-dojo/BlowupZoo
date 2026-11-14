/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP33
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP33

/-!
# The cross kernel against the frozen velocities at nodes `24` to `31` of panel `33`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 33 24 20001 0x1fae8941d40e6226

vel_cross_node residualKernel 33 25 20001 0x567c5d332ad4b06d

vel_cross_node residualKernel 33 26 20001 0xe4b2c8eb5fa26c82

vel_cross_node residualKernel 33 27 20001 0x3cae0109e2608f11

vel_cross_node residualKernel 33 28 20001 0xf68d8cbcb67c2f53

vel_cross_node residualKernel 33 29 20001 0xf28a525069aa8b60

vel_cross_node residualKernel 33 30 20001 0x9c7b86492d7c6fc5

vel_cross_node residualKernel 33 31 20001 0x14fae6eaab950d22

end NavierStokes.Nonuniqueness.Ball
