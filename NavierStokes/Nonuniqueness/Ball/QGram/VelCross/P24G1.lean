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
# The cross kernel against the frozen velocities at nodes `8` to `15` of panel `24`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 24 8 20001 0x3f6cfd6d93e9a979

vel_cross_node residualKernel 24 9 20001 0xa8f9f2fcfec0015b

vel_cross_node residualKernel 24 10 20001 0x67c25fe710a22f18

vel_cross_node residualKernel 24 11 20001 0x315a57bba0c80584

vel_cross_node residualKernel 24 12 20001 0x11f9500332f48a9a

vel_cross_node residualKernel 24 13 20001 0xc1c5a5aa064f94a3

vel_cross_node residualKernel 24 14 20001 0x0259b25c6239fab6

vel_cross_node residualKernel 24 15 20001 0x963f19349624c400

end NavierStokes.Nonuniqueness.Ball
