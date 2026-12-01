/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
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
# The cross kernel against the lower family's frozen velocities at nodes `0` to `15` of panel `24`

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

vel_cross_node velKernel 24 8 20001 0x6059cb5166e692c8

vel_cross_node velKernel 24 9 20001 0x00461fef327b0863

vel_cross_node velKernel 24 10 20001 0x7864a09feb0f11e9

vel_cross_node velKernel 24 11 20001 0x173a9f65ba98865d

vel_cross_node velKernel 24 12 20001 0xbbfd9bb9dacc8dc9

vel_cross_node velKernel 24 13 20001 0xa2c0385970be5908

vel_cross_node velKernel 24 14 20001 0x09f0eec22b4531d2

vel_cross_node velKernel 24 15 20001 0xa2e14626bc6462ca

end NavierStokes.Nonuniqueness.Shifted.Lower
