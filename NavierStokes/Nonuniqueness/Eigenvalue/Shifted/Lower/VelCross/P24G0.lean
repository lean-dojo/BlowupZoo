/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP24
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP24
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `0` to `7` of panel `24`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 24 0 20001 0xb4b36d89b41e9f82

vel_cross_node velKernel 24 1 20001 0xa803c78e4c360a7e

vel_cross_node velKernel 24 2 20001 0xb2143af032c92f25

vel_cross_node velKernel 24 3 20001 0x9e2cfb4efc675728

vel_cross_node velKernel 24 4 20001 0xa209733c0ae20f3a

vel_cross_node velKernel 24 5 20001 0x6efd9969c992b8ce

vel_cross_node velKernel 24 6 20001 0x5b1f8c0c45838296

vel_cross_node velKernel 24 7 20001 0x2dc8d7a04f87a4bc

end NavierStokes.Nonuniqueness.Shifted.Lower
