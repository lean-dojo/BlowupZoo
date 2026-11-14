/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP38
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP38
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `16` to `23` of panel `38`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 38 16 20001 0x848be0e67546baf5

vel_cross_node velKernel 38 17 20001 0x27b5e78a38ba3359

vel_cross_node velKernel 38 18 20001 0xfa5d9ec864d61e63

vel_cross_node velKernel 38 19 20001 0xd39a19f4338845ef

vel_cross_node velKernel 38 20 20001 0x354ecdc9f680c778

vel_cross_node velKernel 38 21 20001 0x25c16d4f94c53c90

vel_cross_node velKernel 38 22 20001 0x28a00795afa9f7a9

vel_cross_node velKernel 38 23 20001 0x12d16712dcce02dd

end NavierStokes.Nonuniqueness.Shifted.Upper
