/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP6
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP6
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `24` to `31` of panel `6`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 6 24 20001 0x6a19bec9f8169e6f

vel_cross_node velKernel 6 25 20001 0x58d0db6ed61615e8

vel_cross_node velKernel 6 26 20001 0xc5e846ef17f4f8eb

vel_cross_node velKernel 6 27 20001 0x76c14808931299f5

vel_cross_node velKernel 6 28 20001 0x22e81fbeba1bf49c

vel_cross_node velKernel 6 29 20001 0x666b0bb40798693e

vel_cross_node velKernel 6 30 20001 0xa8a8b02073019312

vel_cross_node velKernel 6 31 20001 0x5c14f6d300d871a1

end NavierStokes.Nonuniqueness.Shifted.Upper
