/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP26
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP26
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `8` to `15` of panel `26`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 26 8 20001 0x6b84c9f69a9fb299

vel_cross_node velKernel 26 9 20001 0x06d5ca519f745ead

vel_cross_node velKernel 26 10 20001 0x4e9c7e60de278796

vel_cross_node velKernel 26 11 20001 0x2000adfb76de9112

vel_cross_node velKernel 26 12 20001 0xc4fc8d5bf0ad67d1

vel_cross_node velKernel 26 13 20001 0xeb24e946e8607e78

vel_cross_node velKernel 26 14 20001 0xc183c4a7f585f69c

vel_cross_node velKernel 26 15 20001 0xc4f820ac24887cec

end NavierStokes.Nonuniqueness.Shifted.Upper
