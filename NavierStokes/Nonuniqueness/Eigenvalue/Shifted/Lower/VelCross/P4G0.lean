/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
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
# The cross kernel against the lower family's frozen velocities at nodes `0` to `15` of panel `4`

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

vel_cross_node velKernel 4 8 20001 0x45a4586239fc888e

vel_cross_node velKernel 4 9 20001 0xa5a79465e9d544c4

vel_cross_node velKernel 4 10 20001 0x389ec01f8b621606

vel_cross_node velKernel 4 11 20001 0xba68b3a106722885

vel_cross_node velKernel 4 12 20001 0x4ac9be328175966e

vel_cross_node velKernel 4 13 20001 0xf78a131f97f79447

vel_cross_node velKernel 4 14 20001 0xd8759c59af9cbe91

vel_cross_node velKernel 4 15 20001 0x77988cd009e5974a

end NavierStokes.Nonuniqueness.Shifted.Lower
