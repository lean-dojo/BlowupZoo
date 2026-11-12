/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP34
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP34
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `16` to `23` of panel `34`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 34 16 20001 0x9a97e3c286ff06a4

vel_cross_node velKernel 34 17 20001 0x7338afbb0ee8585f

vel_cross_node velKernel 34 18 20001 0xcf92f7402dc604cf

vel_cross_node velKernel 34 19 20001 0x46df0637dd1cecbb

vel_cross_node velKernel 34 20 20001 0x68ee7cd9197d4c4c

vel_cross_node velKernel 34 21 20001 0xa7c966023eb4d890

vel_cross_node velKernel 34 22 20001 0xf0936c9a5b387979

vel_cross_node velKernel 34 23 20001 0xf82db29d6dc85788

end NavierStokes.Nonuniqueness.Shifted.Upper
