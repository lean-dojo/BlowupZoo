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
# The cross kernel against the frozen velocities at nodes `16` to `23` of panel `34`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 34 16 20001 0x265b8da5ae6d0931

vel_cross_node residualKernel 34 17 20001 0xa01cec477193c6de

vel_cross_node residualKernel 34 18 20001 0x0706fb0bce32f25b

vel_cross_node residualKernel 34 19 20001 0xe5a7cb113e5c8197

vel_cross_node residualKernel 34 20 20001 0xc1eb692d87eb1c55

vel_cross_node residualKernel 34 21 20001 0x92e238efcf937658

vel_cross_node residualKernel 34 22 20001 0xa2131a4063d49697

vel_cross_node residualKernel 34 23 20001 0x1a4173204cc8de5b

end NavierStokes.Nonuniqueness.Ball
