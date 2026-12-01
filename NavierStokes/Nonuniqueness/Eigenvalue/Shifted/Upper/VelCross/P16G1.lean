/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP16
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP16
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `16` to `31` of panel `16`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 16 16 20001 0x4977a53fcf10759c

vel_cross_node velKernel 16 17 20001 0x2de409de87c108c5

vel_cross_node velKernel 16 18 20001 0xe38b08e192bc0ed0

vel_cross_node velKernel 16 19 20001 0x4b756c4f12d51658

vel_cross_node velKernel 16 20 20001 0xc54a54e17223956d

vel_cross_node velKernel 16 21 20001 0xe8995382028c010b

vel_cross_node velKernel 16 22 20001 0x5fdb08e15c31a41a

vel_cross_node velKernel 16 23 20001 0xe998b057edc042c6

vel_cross_node velKernel 16 24 20001 0xc87f8ad42b83a1f1

vel_cross_node velKernel 16 25 20001 0x610e5ecd25cf368e

vel_cross_node velKernel 16 26 20001 0xea0be5437e4cd3fd

vel_cross_node velKernel 16 27 20001 0x373f4d88f8aee482

vel_cross_node velKernel 16 28 20001 0xd0c1f5d278eed5c2

vel_cross_node velKernel 16 29 20001 0x333fc019c1dff70f

vel_cross_node velKernel 16 30 20001 0xb977e87f63570f53

vel_cross_node velKernel 16 31 20001 0x56f297656331fa8d

end NavierStokes.Nonuniqueness.Shifted.Upper
