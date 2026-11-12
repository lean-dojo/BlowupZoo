/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP12
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP12
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `8` to `15` of panel `12`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 12 8 20001 0xd243334538618a34

vel_cross_node velKernel 12 9 20001 0x933c46d15fd9b08a

vel_cross_node velKernel 12 10 20001 0xc9200405e74e5499

vel_cross_node velKernel 12 11 20001 0xe68b9ce899953968

vel_cross_node velKernel 12 12 20001 0x3fddaba248b33a0f

vel_cross_node velKernel 12 13 20001 0xaa68c414604c3902

vel_cross_node velKernel 12 14 20001 0xbaf0f65f94b2fb52

vel_cross_node velKernel 12 15 20001 0x7aee3b8883c68dc2

end NavierStokes.Nonuniqueness.Shifted.Lower
