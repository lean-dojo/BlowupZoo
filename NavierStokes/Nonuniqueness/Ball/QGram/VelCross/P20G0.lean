/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP20
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP20

/-!
# The cross kernel against the frozen velocities at nodes `0` to `7` of panel `20`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 20 0 20001 0x0c58b7945de23063

vel_cross_node residualKernel 20 1 20001 0x55e264483ad1e102

vel_cross_node residualKernel 20 2 20001 0xdb1e33d5131fde1d

vel_cross_node residualKernel 20 3 20001 0xa2286a7706bb68b2

vel_cross_node residualKernel 20 4 20001 0x11056af8c58dd2ee

vel_cross_node residualKernel 20 5 20001 0x8c90c0e4a033a232

vel_cross_node residualKernel 20 6 20001 0x0586d5199c8b5257

vel_cross_node residualKernel 20 7 20001 0x756a4b5be87c2a7e

end NavierStokes.Nonuniqueness.Ball
