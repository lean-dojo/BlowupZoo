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
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `16` to `23` of panel `22`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 22 16 20001 0x8a2f91ea762e3360

vel_cross_node velKernel 22 17 20001 0x867ce1354a22041f

vel_cross_node velKernel 22 18 20001 0xc81afa9e77680884

vel_cross_node velKernel 22 19 20001 0x6241c784d6744f92

vel_cross_node velKernel 22 20 20001 0x000197b2593c5199

vel_cross_node velKernel 22 21 20001 0x6363675cdfe4e79f

vel_cross_node velKernel 22 22 20001 0x1ee58f9e4fbd3e5b

vel_cross_node velKernel 22 23 20001 0xe16ac279f6fcd3ba

end NavierStokes.Nonuniqueness.Shifted.Lower
