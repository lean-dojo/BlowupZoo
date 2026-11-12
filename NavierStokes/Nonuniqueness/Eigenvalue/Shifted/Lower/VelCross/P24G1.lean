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
# The cross kernel against the lower family's frozen velocities at nodes `8` to `15` of panel `24`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 24 8 20001 0x6059cb5166e692c8

vel_cross_node velKernel 24 9 20001 0x00461fef327b0863

vel_cross_node velKernel 24 10 20001 0x7864a09feb0f11e9

vel_cross_node velKernel 24 11 20001 0x173a9f65ba98865d

vel_cross_node velKernel 24 12 20001 0xbbfd9bb9dacc8dc9

vel_cross_node velKernel 24 13 20001 0xa2c0385970be5908

vel_cross_node velKernel 24 14 20001 0x09f0eec22b4531d2

vel_cross_node velKernel 24 15 20001 0xa2e14626bc6462ca

end NavierStokes.Nonuniqueness.Shifted.Lower
