/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP22
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP22

/-!
# The cross kernel against the frozen velocities at nodes `24` to `31` of panel `22`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 22 24 20001 0x912b85e39ff4d44c

vel_cross_node residualKernel 22 25 20001 0x428ffd54214415a9

vel_cross_node residualKernel 22 26 20001 0xca7a6cde59ef27e1

vel_cross_node residualKernel 22 27 20001 0xcfcd6f0a4f293938

vel_cross_node residualKernel 22 28 20001 0x7793f2d5989e4a0b

vel_cross_node residualKernel 22 29 20001 0x6332847f60cae2e7

vel_cross_node residualKernel 22 30 20001 0x78f97ce86a7c46a0

vel_cross_node residualKernel 22 31 20001 0x6fe200b776312f3e

end NavierStokes.Nonuniqueness.Ball
