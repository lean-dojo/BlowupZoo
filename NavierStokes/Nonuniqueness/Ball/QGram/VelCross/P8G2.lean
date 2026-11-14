/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP8
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP8

/-!
# The cross kernel against the frozen velocities at nodes `16` to `23` of panel `8`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 8 16 20001 0xcbea76362a16d154

vel_cross_node residualKernel 8 17 20001 0x60420e9cbc46dc38

vel_cross_node residualKernel 8 18 20001 0x8a19d24d13bcbf84

vel_cross_node residualKernel 8 19 20001 0xe8bfec7b6d6d06a0

vel_cross_node residualKernel 8 20 20001 0x3fe43d3056c6291b

vel_cross_node residualKernel 8 21 20001 0xa33387476528b6b8

vel_cross_node residualKernel 8 22 20001 0x033ec14d514ca7ac

vel_cross_node residualKernel 8 23 20001 0xbaf1e0f7c5e5c8c7

end NavierStokes.Nonuniqueness.Ball
