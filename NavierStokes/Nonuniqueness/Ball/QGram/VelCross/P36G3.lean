/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP36
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP36

/-!
# The cross kernel against the frozen velocities at nodes `24` to `31` of panel `36`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 36 24 20001 0x2b909a6ac02c6e02

vel_cross_node residualKernel 36 25 20001 0xa20b7befcbd25853

vel_cross_node residualKernel 36 26 20001 0x059c542f5b06a653

vel_cross_node residualKernel 36 27 20001 0x568576d3764219f4

vel_cross_node residualKernel 36 28 20001 0x0cc4f5e4e4c7b80f

vel_cross_node residualKernel 36 29 20001 0x783e5992dc03c12e

vel_cross_node residualKernel 36 30 20001 0x6f64c84032922660

vel_cross_node residualKernel 36 31 20001 0x28548cd164bfb354

end NavierStokes.Nonuniqueness.Ball
