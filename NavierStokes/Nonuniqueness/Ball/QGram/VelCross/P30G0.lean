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
# The cross kernel against the frozen velocities at nodes `0` to `7` of panel `30`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 30 0 20001 0xa22c0bb12522ae21

vel_cross_node residualKernel 30 1 20001 0x783e7dd89697b38d

vel_cross_node residualKernel 30 2 20001 0x62e91ac64dc57375

vel_cross_node residualKernel 30 3 20001 0x650973054afbc5f7

vel_cross_node residualKernel 30 4 20001 0x8648c40fcd84dd9b

vel_cross_node residualKernel 30 5 20001 0x16d294c37aba9715

vel_cross_node residualKernel 30 6 20001 0xe5247f745afe3e07

vel_cross_node residualKernel 30 7 20001 0xc5aa76e7b49d68ab

end NavierStokes.Nonuniqueness.Ball
