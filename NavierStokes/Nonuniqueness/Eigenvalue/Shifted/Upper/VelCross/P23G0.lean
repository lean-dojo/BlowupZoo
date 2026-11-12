/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP23
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP23
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `0` to `7` of panel `23`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 23 0 20001 0xa92f39848dcc8411

vel_cross_node velKernel 23 1 20001 0x1f4913d6f75d3524

vel_cross_node velKernel 23 2 20001 0x8c4be2151d70d98a

vel_cross_node velKernel 23 3 20001 0xb737a58a8b50f071

vel_cross_node velKernel 23 4 20001 0x2a6418423526a7f8

vel_cross_node velKernel 23 5 20001 0x1c79c004c03dded0

vel_cross_node velKernel 23 6 20001 0xf25cf68aacc0ba90

vel_cross_node velKernel 23 7 20001 0x63cb5cd76e2aab6f

end NavierStokes.Nonuniqueness.Shifted.Upper
