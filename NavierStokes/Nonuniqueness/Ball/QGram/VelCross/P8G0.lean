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
# The cross kernel against the frozen velocities at nodes `0` to `7` of panel `8`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 8 0 20001 0xe6ea71c4c9081ea9

vel_cross_node residualKernel 8 1 20001 0x7c89f5ca3d7da724

vel_cross_node residualKernel 8 2 20001 0xb8a1ae5aadc75fbb

vel_cross_node residualKernel 8 3 20001 0x64a0e8746d5ec5ef

vel_cross_node residualKernel 8 4 20001 0xfa2cf731127f2f1e

vel_cross_node residualKernel 8 5 20001 0xbc318d15347651f8

vel_cross_node residualKernel 8 6 20001 0x22662c077a522e49

vel_cross_node residualKernel 8 7 20001 0x4877030961793dc7

end NavierStokes.Nonuniqueness.Ball
