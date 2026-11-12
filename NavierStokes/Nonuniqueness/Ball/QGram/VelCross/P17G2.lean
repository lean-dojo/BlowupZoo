/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP17
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP17

/-!
# The cross kernel against the frozen velocities at nodes `16` to `23` of panel `17`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 17 16 20001 0x7d68a4f0572164b7

vel_cross_node residualKernel 17 17 20001 0x0c737902e7e06d49

vel_cross_node residualKernel 17 18 20001 0xcfeec31bba7464d4

vel_cross_node residualKernel 17 19 20001 0x15b4f9bf08a217f8

vel_cross_node residualKernel 17 20 20001 0x6eb201f2c13f1611

vel_cross_node residualKernel 17 21 20001 0x90482c97b8d5a434

vel_cross_node residualKernel 17 22 20001 0xe9bbf60e46488ab4

vel_cross_node residualKernel 17 23 20001 0x1870945b0db00633

end NavierStokes.Nonuniqueness.Ball
