/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP30
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP30

/-!
# The cross kernel against the frozen velocities at nodes `16` to `23` of panel `30`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 30 16 20001 0x27c639a331636f0c

vel_cross_node residualKernel 30 17 20001 0x57042e4cccb77d03

vel_cross_node residualKernel 30 18 20001 0x3e2081e286c01685

vel_cross_node residualKernel 30 19 20001 0x3d462d80f85e4d8c

vel_cross_node residualKernel 30 20 20001 0xb279b41433391c27

vel_cross_node residualKernel 30 21 20001 0x6ce5c6d90f2ef4e8

vel_cross_node residualKernel 30 22 20001 0x256f2c22beab4d02

vel_cross_node residualKernel 30 23 20001 0xab944f70cc3e2420

end NavierStokes.Nonuniqueness.Ball
