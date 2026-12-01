/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP4
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP4
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `16` to `31` of panel `4`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 4 16 20001 0xa7f4316c5bbc0499

vel_cross_node velKernel 4 17 20001 0x25e4739e8b99fe21

vel_cross_node velKernel 4 18 20001 0x818fffe81db5a404

vel_cross_node velKernel 4 19 20001 0xfc6d4f1f6df9b2d6

vel_cross_node velKernel 4 20 20001 0x87365bd025077deb

vel_cross_node velKernel 4 21 20001 0xc091ef346df7ee20

vel_cross_node velKernel 4 22 20001 0xd61399ce44da0492

vel_cross_node velKernel 4 23 20001 0x7c04064df41454e7

vel_cross_node velKernel 4 24 20001 0x1f3847da237d0a35

vel_cross_node velKernel 4 25 20001 0xd4e77ca261da440d

vel_cross_node velKernel 4 26 20001 0x8f17684e8b3a01c7

vel_cross_node velKernel 4 27 20001 0x6e2afcd5705603c2

vel_cross_node velKernel 4 28 20001 0xbc0648ff789c2973

vel_cross_node velKernel 4 29 20001 0x70cf2042c71f8da9

vel_cross_node velKernel 4 30 20001 0xcf41517a2115b4bb

vel_cross_node velKernel 4 31 20001 0xa3d370e45fc63060

end NavierStokes.Nonuniqueness.Shifted.Upper
