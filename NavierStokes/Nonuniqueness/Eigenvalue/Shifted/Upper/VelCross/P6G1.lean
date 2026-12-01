/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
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
# The cross kernel against the upper family's frozen velocities at nodes `16` to `31` of panel `6`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 6 16 20001 0x3a3e41524530a842

vel_cross_node velKernel 6 17 20001 0xa972145f2d0f26fe

vel_cross_node velKernel 6 18 20001 0x7c3b765d5fd65f5b

vel_cross_node velKernel 6 19 20001 0x9c5a088bdcc2bbb4

vel_cross_node velKernel 6 20 20001 0x53b3391d764cb25b

vel_cross_node velKernel 6 21 20001 0x9367c1170b6fb591

vel_cross_node velKernel 6 22 20001 0x609bac6f785eee73

vel_cross_node velKernel 6 23 20001 0xe4052c5dcf5a8dfe

vel_cross_node velKernel 6 24 20001 0x6a19bec9f8169e6f

vel_cross_node velKernel 6 25 20001 0x58d0db6ed61615e8

vel_cross_node velKernel 6 26 20001 0xc5e846ef17f4f8eb

vel_cross_node velKernel 6 27 20001 0x76c14808931299f5

vel_cross_node velKernel 6 28 20001 0x22e81fbeba1bf49c

vel_cross_node velKernel 6 29 20001 0x666b0bb40798693e

vel_cross_node velKernel 6 30 20001 0xa8a8b02073019312

vel_cross_node velKernel 6 31 20001 0x5c14f6d300d871a1

end NavierStokes.Nonuniqueness.Shifted.Upper
