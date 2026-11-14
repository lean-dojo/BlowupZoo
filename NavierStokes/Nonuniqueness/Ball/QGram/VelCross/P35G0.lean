/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP35
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP35

/-!
# The cross kernel against the frozen velocities at nodes `0` to `7` of panel `35`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 35 0 20001 0x3420a8caf98358cf

vel_cross_node residualKernel 35 1 20001 0xd95b78576ce450d8

vel_cross_node residualKernel 35 2 20001 0x6ab9ff496e6fb9f7

vel_cross_node residualKernel 35 3 20001 0x22f6ce32fe27dd7c

vel_cross_node residualKernel 35 4 20001 0xffcd429a89ed4986

vel_cross_node residualKernel 35 5 20001 0x9eeff380d18ae3c0

vel_cross_node residualKernel 35 6 20001 0xbed4f4bf2d8fc2f9

vel_cross_node residualKernel 35 7 20001 0xe690d9d5e7e22d3c

end NavierStokes.Nonuniqueness.Ball
