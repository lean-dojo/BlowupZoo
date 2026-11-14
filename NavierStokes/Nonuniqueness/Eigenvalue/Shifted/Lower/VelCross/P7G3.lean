/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP7
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP7
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `24` to `31` of panel `7`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 7 24 20001 0xb57a29f496a04df9

vel_cross_node velKernel 7 25 20001 0xe40cd56e70827bf1

vel_cross_node velKernel 7 26 20001 0x241f6c1f56e563f3

vel_cross_node velKernel 7 27 20001 0xf4452ddc1fac7fdb

vel_cross_node velKernel 7 28 20001 0xb847b351120c390d

vel_cross_node velKernel 7 29 20001 0xff72d60da843169b

vel_cross_node velKernel 7 30 20001 0xdc55dda365ee0fcd

vel_cross_node velKernel 7 31 20001 0x779268653856b2be

end NavierStokes.Nonuniqueness.Shifted.Lower
