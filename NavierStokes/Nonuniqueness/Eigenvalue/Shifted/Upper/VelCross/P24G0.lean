/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP24
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP24
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `0` to `15` of panel `24`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 24 0 20001 0x2830cadaf349bf3e

vel_cross_node velKernel 24 1 20001 0x773ef166f5b5605d

vel_cross_node velKernel 24 2 20001 0x6cc93493cac9daa2

vel_cross_node velKernel 24 3 20001 0xda9e0cc63d63b477

vel_cross_node velKernel 24 4 20001 0xf4fd834e73b9c1da

vel_cross_node velKernel 24 5 20001 0xddc5238a339ebee3

vel_cross_node velKernel 24 6 20001 0x3f61d0bd97a73d31

vel_cross_node velKernel 24 7 20001 0x44ac2b922a1745a4

vel_cross_node velKernel 24 8 20001 0x3eff21be38e454b2

vel_cross_node velKernel 24 9 20001 0x9318f682a0a5677d

vel_cross_node velKernel 24 10 20001 0x82e252137c411472

vel_cross_node velKernel 24 11 20001 0x23a3b192f22f6851

vel_cross_node velKernel 24 12 20001 0x1c07276ee941a50f

vel_cross_node velKernel 24 13 20001 0x964ac4d138f70a62

vel_cross_node velKernel 24 14 20001 0x5db4e470653eb3e9

vel_cross_node velKernel 24 15 20001 0xc773010f245c833a

end NavierStokes.Nonuniqueness.Shifted.Upper
