/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP2
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `16` to `31` of panel `2`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 2 16 20001 0x4829506c05b70a35

vel_cross_node velKernel 2 17 20001 0x5180e6e4d4a09a88

vel_cross_node velKernel 2 18 20001 0xd89c64709656bde1

vel_cross_node velKernel 2 19 20001 0xce6c0a9b9793f08c

vel_cross_node velKernel 2 20 20001 0x44f47bff8393f335

vel_cross_node velKernel 2 21 20001 0x48a532bb271a0f86

vel_cross_node velKernel 2 22 20001 0x1fb2d9994ebe3459

vel_cross_node velKernel 2 23 20001 0xa74071e9c53b5633

vel_cross_node velKernel 2 24 20001 0x978dbfffe17dadc8

vel_cross_node velKernel 2 25 20001 0x81a7ae1b35e3bb2c

vel_cross_node velKernel 2 26 20001 0x25ac9495dcfd8d3b

vel_cross_node velKernel 2 27 20001 0x8555fa1b4a6c20fa

vel_cross_node velKernel 2 28 20001 0x2e894e5debeed698

vel_cross_node velKernel 2 29 20001 0x0488be6a7565c9ac

vel_cross_node velKernel 2 30 20001 0x5c9bad140aca3df2

vel_cross_node velKernel 2 31 20001 0x9e0c5e440ce293ad

end NavierStokes.Nonuniqueness.Shifted.Upper
