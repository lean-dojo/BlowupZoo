/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP39
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP39

/-!
# The cross kernel against the frozen velocities at nodes `0` to `7` of panel `39`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 39 0 20001 0x2acd4697487400a4

vel_cross_node residualKernel 39 1 20001 0x015f0a972608a2f4

vel_cross_node residualKernel 39 2 20001 0x91d977763ddaff4e

vel_cross_node residualKernel 39 3 20001 0x1de6311b17b8a1c2

vel_cross_node residualKernel 39 4 20001 0x6b354095a3d1e3ea

vel_cross_node residualKernel 39 5 20001 0xc3fdf98a6b4af9e5

vel_cross_node residualKernel 39 6 20001 0xe8a2b5c794f0cc06

vel_cross_node residualKernel 39 7 20001 0x0e17bf3e4eb0a3be

end NavierStokes.Nonuniqueness.Ball
