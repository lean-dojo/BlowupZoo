/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP15
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP15
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `8` to `15` of panel `15`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 15 8 20001 0xeb48f9db96ce7cc3

vel_cross_node velKernel 15 9 20001 0xdc77df72b9222403

vel_cross_node velKernel 15 10 20001 0x65df3cb8dd741265

vel_cross_node velKernel 15 11 20001 0x83542e3111635472

vel_cross_node velKernel 15 12 20001 0x0d6b5ad2219ac5a6

vel_cross_node velKernel 15 13 20001 0x29d1d830e0598ce2

vel_cross_node velKernel 15 14 20001 0xa4100a6a69e96079

vel_cross_node velKernel 15 15 20001 0x705fd060cdcdbe7c

end NavierStokes.Nonuniqueness.Shifted.Upper
