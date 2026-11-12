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
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `0` to `7` of panel `9`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 9 0 20001 0x670dc7d8184e1c15

vel_cross_node velKernel 9 1 20001 0xd2e0d7ef7f439893

vel_cross_node velKernel 9 2 20001 0xd6cb709d55fdfa29

vel_cross_node velKernel 9 3 20001 0xb5239ef565fab9d3

vel_cross_node velKernel 9 4 20001 0x293b924ced0f7f30

vel_cross_node velKernel 9 5 20001 0x0fa4063c7d730f2a

vel_cross_node velKernel 9 6 20001 0x7ca71a1b88d735bf

vel_cross_node velKernel 9 7 20001 0xa0f708eb064583ec

end NavierStokes.Nonuniqueness.Shifted.Lower
