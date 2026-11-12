/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP28
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP28
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `16` to `23` of panel `28`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 28 16 20001 0x45de3a900c2f259d

vel_cross_node velKernel 28 17 20001 0x502082985714b9fe

vel_cross_node velKernel 28 18 20001 0xe59ddf25da4f2d52

vel_cross_node velKernel 28 19 20001 0x1619f7c291a9ef2f

vel_cross_node velKernel 28 20 20001 0x4e6f772ff10934fa

vel_cross_node velKernel 28 21 20001 0xe82bb5671c560be0

vel_cross_node velKernel 28 22 20001 0x4b35aeb17478fd85

vel_cross_node velKernel 28 23 20001 0xc1cfa6cc090015d6

end NavierStokes.Nonuniqueness.Shifted.Upper
