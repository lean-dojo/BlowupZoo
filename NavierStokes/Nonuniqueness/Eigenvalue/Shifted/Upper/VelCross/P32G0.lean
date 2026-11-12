/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP32
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP32
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `0` to `7` of panel `32`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 32 0 20001 0xc3b86a2cb97d453b

vel_cross_node velKernel 32 1 20001 0xa04325d6fb2d63fe

vel_cross_node velKernel 32 2 20001 0xab516b4740f7e88d

vel_cross_node velKernel 32 3 20001 0x67d27035abc683ca

vel_cross_node velKernel 32 4 20001 0xc61ccc5cdab81a6d

vel_cross_node velKernel 32 5 20001 0xa1167a1ec209b230

vel_cross_node velKernel 32 6 20001 0x24a341f957bed9e9

vel_cross_node velKernel 32 7 20001 0xcea1a8438acc29f9

end NavierStokes.Nonuniqueness.Shifted.Upper
