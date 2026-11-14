/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP27
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP27

/-!
# The cross kernel against the frozen velocities at nodes `24` to `31` of panel `27`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 27 24 20001 0xd9b4ae5747e39f6f

vel_cross_node residualKernel 27 25 20001 0x17d33cf37ccb1129

vel_cross_node residualKernel 27 26 20001 0x75634da0598c5197

vel_cross_node residualKernel 27 27 20001 0x7b6d4b34ffb8b908

vel_cross_node residualKernel 27 28 20001 0x314d652eec6bc02a

vel_cross_node residualKernel 27 29 20001 0xd9f3380ab4ddf0ce

vel_cross_node residualKernel 27 30 20001 0x08a05f6b23f29b21

vel_cross_node residualKernel 27 31 20001 0x85fe9d4fdd511e99

end NavierStokes.Nonuniqueness.Ball
