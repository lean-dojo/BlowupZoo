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
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `16` to `23` of panel `22`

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

end NavierStokes.Nonuniqueness.Shifted.Upper
