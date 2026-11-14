/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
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
# The cross kernel against the upper family's frozen velocities at nodes `24` to `31` of panel `36`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 36 24 20001 0x245a80e59637f87a

vel_cross_node velKernel 36 25 20001 0x8dc760175e01c804

vel_cross_node velKernel 36 26 20001 0xb8e0a00dba3d3f67

vel_cross_node velKernel 36 27 20001 0x0730e1404dd80193

vel_cross_node velKernel 36 28 20001 0x7d8813ef17c52174

vel_cross_node velKernel 36 29 20001 0x37a341ff79b11869

vel_cross_node velKernel 36 30 20001 0x347657cebaf330f1

vel_cross_node velKernel 36 31 20001 0x3a370aea8b42d035

end NavierStokes.Nonuniqueness.Shifted.Upper
