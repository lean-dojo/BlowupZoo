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
# The cross kernel against the frozen velocities at nodes `16` to `23` of panel `9`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 9 16 20001 0xcf9556b1e85dc2da

vel_cross_node residualKernel 9 17 20001 0x5102f80371235a4a

vel_cross_node residualKernel 9 18 20001 0x876c0011a7f8b8f1

vel_cross_node residualKernel 9 19 20001 0x0475a5df8a54e0df

vel_cross_node residualKernel 9 20 20001 0x150bdf4981a9a77c

vel_cross_node residualKernel 9 21 20001 0xa70a3ba58e4030f5

vel_cross_node residualKernel 9 22 20001 0x03a4c9c57668d62b

vel_cross_node residualKernel 9 23 20001 0x28ec569b816cb110

end NavierStokes.Nonuniqueness.Ball
