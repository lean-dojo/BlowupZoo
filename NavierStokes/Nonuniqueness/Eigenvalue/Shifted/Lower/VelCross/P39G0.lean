/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP39
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP39
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `0` to `7` of panel `39`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 39 0 20001 0x4a7ad3d995c848c9

vel_cross_node velKernel 39 1 20001 0xa4a29afb989a2db9

vel_cross_node velKernel 39 2 20001 0x1aeccb31397bc492

vel_cross_node velKernel 39 3 20001 0x8c6ee8a5ecc2dce4

vel_cross_node velKernel 39 4 20001 0xb3f03149f10f813e

vel_cross_node velKernel 39 5 20001 0x6ed95944652491b4

vel_cross_node velKernel 39 6 20001 0xa45906c82cfaf639

vel_cross_node velKernel 39 7 20001 0xc33f3f561eb4bf7f

end NavierStokes.Nonuniqueness.Shifted.Lower
