/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP24
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP24

/-!
# The cross kernel against the frozen velocities at nodes `16` to `23` of panel `24`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 24 16 20001 0xff86a8e96afee939

vel_cross_node residualKernel 24 17 20001 0x4fab0145dff74078

vel_cross_node residualKernel 24 18 20001 0x5eb2320f7f4dbb72

vel_cross_node residualKernel 24 19 20001 0x4a322549a212da6b

vel_cross_node residualKernel 24 20 20001 0x655da3bdf4a7e397

vel_cross_node residualKernel 24 21 20001 0x66bfc56a0adbec91

vel_cross_node residualKernel 24 22 20001 0x55d67c2bb1ec9536

vel_cross_node residualKernel 24 23 20001 0x487aab242e5a2f8c

end NavierStokes.Nonuniqueness.Ball
