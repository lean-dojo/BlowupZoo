/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP4
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP4

/-!
# The cross kernel against the frozen velocities at nodes `24` to `31` of panel `4`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 4 24 20001 0xa9babe317d812d23

vel_cross_node residualKernel 4 25 20001 0x5ba65815d7894ad8

vel_cross_node residualKernel 4 26 20001 0x0187072c4c38c196

vel_cross_node residualKernel 4 27 20001 0x80d54d413e67bdb1

vel_cross_node residualKernel 4 28 20001 0x1dd0a50dd2dd50b5

vel_cross_node residualKernel 4 29 20001 0xd41d48a2cf70dc0e

vel_cross_node residualKernel 4 30 20001 0x5bf986da51091764

vel_cross_node residualKernel 4 31 20001 0x44c4f519b880f16e

end NavierStokes.Nonuniqueness.Ball
