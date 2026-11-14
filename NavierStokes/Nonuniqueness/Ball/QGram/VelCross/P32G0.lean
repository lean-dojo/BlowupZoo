/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP32
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP32

/-!
# The cross kernel against the frozen velocities at nodes `0` to `7` of panel `32`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 32 0 20001 0x83145e1b29797d4c

vel_cross_node residualKernel 32 1 20001 0xd3d596ebe0198f48

vel_cross_node residualKernel 32 2 20001 0x7fd79ac050c397ab

vel_cross_node residualKernel 32 3 20001 0xfbd188c422ec0dcc

vel_cross_node residualKernel 32 4 20001 0xaee4406aa8e6df29

vel_cross_node residualKernel 32 5 20001 0xa07dad680d76c17e

vel_cross_node residualKernel 32 6 20001 0x19ed8f3a29b64d93

vel_cross_node residualKernel 32 7 20001 0xa13684b0e0e2f905

end NavierStokes.Nonuniqueness.Ball
