/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP7
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP7
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `0` to `7` of panel `7`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 7 0 20001 0xb736f076fa42d29e

vel_cross_node velKernel 7 1 20001 0xd6a228bd8b1dfc80

vel_cross_node velKernel 7 2 20001 0x820dcf98c5a28d65

vel_cross_node velKernel 7 3 20001 0x9c7bce291428c998

vel_cross_node velKernel 7 4 20001 0x1d3fe113d713994d

vel_cross_node velKernel 7 5 20001 0x3877721d46c1af29

vel_cross_node velKernel 7 6 20001 0x160c1dde2ad56496

vel_cross_node velKernel 7 7 20001 0x74bc62a7ba419094

end NavierStokes.Nonuniqueness.Shifted.Upper
