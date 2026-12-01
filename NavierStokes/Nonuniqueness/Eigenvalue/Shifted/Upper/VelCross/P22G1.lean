/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP22
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP22
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `16` to `31` of panel `22`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 22 16 20001 0x784a11aa5d197102

vel_cross_node velKernel 22 17 20001 0x470795ed3327743d

vel_cross_node velKernel 22 18 20001 0x48be84cb078b12a0

vel_cross_node velKernel 22 19 20001 0x1f9b90c5d158512b

vel_cross_node velKernel 22 20 20001 0xa63a600b4417d0d8

vel_cross_node velKernel 22 21 20001 0x8e03b068703735e3

vel_cross_node velKernel 22 22 20001 0x2bf8ea306dff14e7

vel_cross_node velKernel 22 23 20001 0x0ff2f952d1f9ad43

vel_cross_node velKernel 22 24 20001 0x685e6542c2634721

vel_cross_node velKernel 22 25 20001 0xbc3d68577012271d

vel_cross_node velKernel 22 26 20001 0x2f8085ccc5503af8

vel_cross_node velKernel 22 27 20001 0x9834fe4afd90a60e

vel_cross_node velKernel 22 28 20001 0x3dbaf15487ee650d

vel_cross_node velKernel 22 29 20001 0xf9d1c8430942d2cd

vel_cross_node velKernel 22 30 20001 0x6ecb2f4ee7c7ae11

vel_cross_node velKernel 22 31 20001 0xfdc1bd1a3c64fa6e

end NavierStokes.Nonuniqueness.Shifted.Upper
