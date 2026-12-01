/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP3
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP3
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `16` to `31` of panel `3`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 3 16 20001 0x6b6f59517e7456f3

vel_cross_node velKernel 3 17 20001 0x0444ff240639a0f2

vel_cross_node velKernel 3 18 20001 0x2dfe36592df3013d

vel_cross_node velKernel 3 19 20001 0x118207ec7a5bee92

vel_cross_node velKernel 3 20 20001 0xb6e8991df51dba99

vel_cross_node velKernel 3 21 20001 0x078190bb855d70e5

vel_cross_node velKernel 3 22 20001 0x84db2a822272eba3

vel_cross_node velKernel 3 23 20001 0xe81e31fd44a4b188

vel_cross_node velKernel 3 24 20001 0xc1f08bf1d52bfad3

vel_cross_node velKernel 3 25 20001 0xfb8ebe8adcaaf2f5

vel_cross_node velKernel 3 26 20001 0xf1d375e15ad9265e

vel_cross_node velKernel 3 27 20001 0xf54fede08cf23e0a

vel_cross_node velKernel 3 28 20001 0x9c8ca8ec4e107efe

vel_cross_node velKernel 3 29 20001 0x095d29c3a99e0581

vel_cross_node velKernel 3 30 20001 0xb31158910b63bac4

vel_cross_node velKernel 3 31 20001 0xa6b73c9fdce70ec7

end NavierStokes.Nonuniqueness.Shifted.Upper
