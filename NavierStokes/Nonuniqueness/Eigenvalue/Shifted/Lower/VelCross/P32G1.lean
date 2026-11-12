/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP32
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP32
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `8` to `15` of panel `32`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 32 8 20001 0x52ed11b68bb4363e

vel_cross_node velKernel 32 9 20001 0x6c5968757de51be5

vel_cross_node velKernel 32 10 20001 0xed0f96da4b6b18e5

vel_cross_node velKernel 32 11 20001 0xf35c92b4465031b7

vel_cross_node velKernel 32 12 20001 0x8a1b3d6982fdb31a

vel_cross_node velKernel 32 13 20001 0x764512aa738c38ac

vel_cross_node velKernel 32 14 20001 0x465973268f69f9cf

vel_cross_node velKernel 32 15 20001 0x3e8ff555ca13b37d

end NavierStokes.Nonuniqueness.Shifted.Lower
