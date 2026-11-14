/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP1
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `8` to `15` of panel `1`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 1 8 20001 0xe28b2f565aad5adb

vel_cross_node velKernel 1 9 20001 0x36af4b8614450476

vel_cross_node velKernel 1 10 20001 0x2a2700d63e02c3f0

vel_cross_node velKernel 1 11 20001 0xf4a568ddaa2a12cc

vel_cross_node velKernel 1 12 20001 0x2de80e229f7b1eb3

vel_cross_node velKernel 1 13 20001 0x44d7bf0941804cd5

vel_cross_node velKernel 1 14 20001 0x99874b8e4cf0e460

vel_cross_node velKernel 1 15 20001 0x03f63b63a6485d75

end NavierStokes.Nonuniqueness.Shifted.Upper
