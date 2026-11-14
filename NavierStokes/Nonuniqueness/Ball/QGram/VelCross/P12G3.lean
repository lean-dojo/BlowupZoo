/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP12
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP12

/-!
# The cross kernel against the frozen velocities at nodes `24` to `31` of panel `12`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 12 24 20001 0xf5174f10bdfd0686

vel_cross_node residualKernel 12 25 20001 0xeb4689f7840769e7

vel_cross_node residualKernel 12 26 20001 0x6bc4992799bb930e

vel_cross_node residualKernel 12 27 20001 0x1ec70a52816c2c13

vel_cross_node residualKernel 12 28 20001 0x9ed0a4d1929a2d19

vel_cross_node residualKernel 12 29 20001 0x034880111459c72f

vel_cross_node residualKernel 12 30 20001 0x73f1bf926e4f2e6c

vel_cross_node residualKernel 12 31 20001 0x02dc4cddb483866f

end NavierStokes.Nonuniqueness.Ball
