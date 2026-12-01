/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP36
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP36
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `16` to `31` of panel `36`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 36 16 20001 0x2bb68b1b042f776c

vel_cross_node velKernel 36 17 20001 0x125db830df14cdcd

vel_cross_node velKernel 36 18 20001 0x90e99d3030c664b9

vel_cross_node velKernel 36 19 20001 0x64f5cba013e4a33a

vel_cross_node velKernel 36 20 20001 0x1b337c14511a2b2b

vel_cross_node velKernel 36 21 20001 0x64be481e75daef15

vel_cross_node velKernel 36 22 20001 0xb36077474b1a97dd

vel_cross_node velKernel 36 23 20001 0xf420c4d57006e07b

vel_cross_node velKernel 36 24 20001 0x245a80e59637f87a

vel_cross_node velKernel 36 25 20001 0x8dc760175e01c804

vel_cross_node velKernel 36 26 20001 0xb8e0a00dba3d3f67

vel_cross_node velKernel 36 27 20001 0x0730e1404dd80193

vel_cross_node velKernel 36 28 20001 0x7d8813ef17c52174

vel_cross_node velKernel 36 29 20001 0x37a341ff79b11869

vel_cross_node velKernel 36 30 20001 0x347657cebaf330f1

vel_cross_node velKernel 36 31 20001 0x3a370aea8b42d035

end NavierStokes.Nonuniqueness.Shifted.Upper
