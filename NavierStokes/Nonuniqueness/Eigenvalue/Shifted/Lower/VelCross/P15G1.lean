/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP15
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP15
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `16` to `31` of panel `15`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 15 16 20001 0x42ef7a1ef00ae406

vel_cross_node velKernel 15 17 20001 0x6498842758e80972

vel_cross_node velKernel 15 18 20001 0x6146f94786b3384b

vel_cross_node velKernel 15 19 20001 0xfb778e63797137da

vel_cross_node velKernel 15 20 20001 0x29f7dc1791a916ec

vel_cross_node velKernel 15 21 20001 0x1d11865daf658cae

vel_cross_node velKernel 15 22 20001 0x52659b18c7e7cd5e

vel_cross_node velKernel 15 23 20001 0xa3678100aa5beea9

vel_cross_node velKernel 15 24 20001 0x7b568ae6041efa0a

vel_cross_node velKernel 15 25 20001 0xa5cbae8842809873

vel_cross_node velKernel 15 26 20001 0x139b6829660832f8

vel_cross_node velKernel 15 27 20001 0x88c963208e2d6e45

vel_cross_node velKernel 15 28 20001 0x20048a7ebd1fad3e

vel_cross_node velKernel 15 29 20001 0x1e57e4dab8b8facb

vel_cross_node velKernel 15 30 20001 0x65976a54ab035b4a

vel_cross_node velKernel 15 31 20001 0x8f433386da821b5d

end NavierStokes.Nonuniqueness.Shifted.Lower
