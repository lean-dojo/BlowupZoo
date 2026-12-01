/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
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
# The cross kernel against the upper family's frozen velocities at nodes `0` to `15` of panel `26`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 26 0 20001 0x5c978135c24d0484

vel_cross_node velKernel 26 1 20001 0x5239a6a995e0e0a0

vel_cross_node velKernel 26 2 20001 0x6e7e36814aade6f6

vel_cross_node velKernel 26 3 20001 0x4e9e48e59f6cc092

vel_cross_node velKernel 26 4 20001 0xe6b549fac8559d76

vel_cross_node velKernel 26 5 20001 0xd868ca22b280859f

vel_cross_node velKernel 26 6 20001 0xfa6fa6de7b08b82d

vel_cross_node velKernel 26 7 20001 0x6c4e87e56a516cee

vel_cross_node velKernel 26 8 20001 0x6b84c9f69a9fb299

vel_cross_node velKernel 26 9 20001 0x06d5ca519f745ead

vel_cross_node velKernel 26 10 20001 0x4e9c7e60de278796

vel_cross_node velKernel 26 11 20001 0x2000adfb76de9112

vel_cross_node velKernel 26 12 20001 0xc4fc8d5bf0ad67d1

vel_cross_node velKernel 26 13 20001 0xeb24e946e8607e78

vel_cross_node velKernel 26 14 20001 0xc183c4a7f585f69c

vel_cross_node velKernel 26 15 20001 0xc4f820ac24887cec

end NavierStokes.Nonuniqueness.Shifted.Upper
