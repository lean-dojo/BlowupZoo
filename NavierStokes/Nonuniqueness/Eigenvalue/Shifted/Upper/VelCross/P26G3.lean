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
# The cross kernel against the upper family's frozen velocities at nodes `24` to `31` of panel `26`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 26 24 20001 0xfd7f04ff2d65d65f

vel_cross_node velKernel 26 25 20001 0xf8089b78688c54fc

vel_cross_node velKernel 26 26 20001 0x93e98951b0f4af05

vel_cross_node velKernel 26 27 20001 0x6a3428278d4ab98a

vel_cross_node velKernel 26 28 20001 0x5452ddeca591535c

vel_cross_node velKernel 26 29 20001 0xda327eeeaa0ebd6c

vel_cross_node velKernel 26 30 20001 0x939640b6e45d7426

vel_cross_node velKernel 26 31 20001 0x1956b03a62be7264

end NavierStokes.Nonuniqueness.Shifted.Upper
