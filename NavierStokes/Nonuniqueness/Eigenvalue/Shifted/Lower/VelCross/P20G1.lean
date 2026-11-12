/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP20
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP20
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `8` to `15` of panel `20`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 20 8 20001 0x98305695a7456a1a

vel_cross_node velKernel 20 9 20001 0xd29defdc4b64a6df

vel_cross_node velKernel 20 10 20001 0x73f62079bc0e7cac

vel_cross_node velKernel 20 11 20001 0x4d7385c03cc26399

vel_cross_node velKernel 20 12 20001 0xc79abde2bc57975f

vel_cross_node velKernel 20 13 20001 0x3b75400d17ec322d

vel_cross_node velKernel 20 14 20001 0x3d9d067e24e4232e

vel_cross_node velKernel 20 15 20001 0xabf978c56651b41e

end NavierStokes.Nonuniqueness.Shifted.Lower
