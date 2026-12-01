/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP8
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP8

/-!
# The cross kernel against the frozen velocities at nodes `0` to `15` of panel `8`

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

vel_cross_node residualKernel 8 8 20001 0x66944e771ead8e63

vel_cross_node residualKernel 8 9 20001 0x601d9ea4ef95fcf0

vel_cross_node residualKernel 8 10 20001 0x29f50a6087d70c77

vel_cross_node residualKernel 8 11 20001 0x48fd34d02421e7d3

vel_cross_node residualKernel 8 12 20001 0x6af239850155ca8f

vel_cross_node residualKernel 8 13 20001 0xa00254c8772e9c06

vel_cross_node residualKernel 8 14 20001 0xd2f76f704266c244

vel_cross_node residualKernel 8 15 20001 0x1b40608027493193

end NavierStokes.Nonuniqueness.Ball
