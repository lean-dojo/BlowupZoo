/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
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
# The cross kernel against the upper family's frozen velocities at nodes `24` to `31` of panel `16`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 16 24 20001 0xc87f8ad42b83a1f1

vel_cross_node velKernel 16 25 20001 0x610e5ecd25cf368e

vel_cross_node velKernel 16 26 20001 0xea0be5437e4cd3fd

vel_cross_node velKernel 16 27 20001 0x373f4d88f8aee482

vel_cross_node velKernel 16 28 20001 0xd0c1f5d278eed5c2

vel_cross_node velKernel 16 29 20001 0x333fc019c1dff70f

vel_cross_node velKernel 16 30 20001 0xb977e87f63570f53

vel_cross_node velKernel 16 31 20001 0x56f297656331fa8d

end NavierStokes.Nonuniqueness.Shifted.Upper
