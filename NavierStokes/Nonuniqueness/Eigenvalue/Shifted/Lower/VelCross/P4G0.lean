/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP4
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP4
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `0` to `7` of panel `4`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 4 0 20001 0xcfa1487cf4cdc229

vel_cross_node velKernel 4 1 20001 0xe2de6ccf543e5f16

vel_cross_node velKernel 4 2 20001 0x08071f94bf594d8c

vel_cross_node velKernel 4 3 20001 0xb13cd0aa8e528968

vel_cross_node velKernel 4 4 20001 0xf2c7731be57b7517

vel_cross_node velKernel 4 5 20001 0xd6194d205229f777

vel_cross_node velKernel 4 6 20001 0x0ff6fc44b95025a4

vel_cross_node velKernel 4 7 20001 0xac48509a336d1c96

end NavierStokes.Nonuniqueness.Shifted.Lower
