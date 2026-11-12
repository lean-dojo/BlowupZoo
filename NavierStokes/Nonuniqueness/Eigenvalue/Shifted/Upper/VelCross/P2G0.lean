/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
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
# The cross kernel against the upper family's frozen velocities at nodes `0` to `7` of panel `2`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 2 0 20001 0x61038104af67f694

vel_cross_node velKernel 2 1 20001 0xcc706ae74d253f39

vel_cross_node velKernel 2 2 20001 0xadb63200ba894281

vel_cross_node velKernel 2 3 20001 0xdd03483cdc2ad787

vel_cross_node velKernel 2 4 20001 0xb7344eaeac379824

vel_cross_node velKernel 2 5 20001 0x47dc6c5259b6f0f9

vel_cross_node velKernel 2 6 20001 0x45a32ef1ae4f4731

vel_cross_node velKernel 2 7 20001 0x5b18ab999cb25b1a

end NavierStokes.Nonuniqueness.Shifted.Upper
