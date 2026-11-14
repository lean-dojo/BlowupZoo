/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP9
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP9

/-!
# The cross kernel against the frozen velocities at nodes `8` to `15` of panel `9`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 9 8 20001 0xbb4e5f728092309e

vel_cross_node residualKernel 9 9 20001 0x091522f3a0171f8d

vel_cross_node residualKernel 9 10 20001 0xcf6db6de371cb5da

vel_cross_node residualKernel 9 11 20001 0x98a0282982b516e0

vel_cross_node residualKernel 9 12 20001 0x797b5b7bbe12bbc2

vel_cross_node residualKernel 9 13 20001 0xd7dc2bc546ffb6c2

vel_cross_node residualKernel 9 14 20001 0x788d24c7c4f78d7d

vel_cross_node residualKernel 9 15 20001 0xbaec4796a4d58292

end NavierStokes.Nonuniqueness.Ball
