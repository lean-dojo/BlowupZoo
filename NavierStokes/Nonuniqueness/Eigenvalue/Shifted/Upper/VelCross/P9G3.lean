/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP9
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP9
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `24` to `31` of panel `9`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 9 24 20001 0x63b5cb00fa0bc140

vel_cross_node velKernel 9 25 20001 0x53958b61740673f7

vel_cross_node velKernel 9 26 20001 0xda9947c0a95f99d1

vel_cross_node velKernel 9 27 20001 0x4bbd2616ffc942e0

vel_cross_node velKernel 9 28 20001 0x6d3f1a2183274ee7

vel_cross_node velKernel 9 29 20001 0x2e268880ce3c9545

vel_cross_node velKernel 9 30 20001 0x34f43e61f3061835

vel_cross_node velKernel 9 31 20001 0xa7dc1106cd90f910

end NavierStokes.Nonuniqueness.Shifted.Upper
