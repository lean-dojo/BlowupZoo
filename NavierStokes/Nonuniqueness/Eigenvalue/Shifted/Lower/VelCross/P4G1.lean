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
# The cross kernel against the lower family's frozen velocities at nodes `8` to `15` of panel `4`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 4 8 20001 0x45a4586239fc888e

vel_cross_node velKernel 4 9 20001 0xa5a79465e9d544c4

vel_cross_node velKernel 4 10 20001 0x389ec01f8b621606

vel_cross_node velKernel 4 11 20001 0xba68b3a106722885

vel_cross_node velKernel 4 12 20001 0x4ac9be328175966e

vel_cross_node velKernel 4 13 20001 0xf78a131f97f79447

vel_cross_node velKernel 4 14 20001 0xd8759c59af9cbe91

vel_cross_node velKernel 4 15 20001 0x77988cd009e5974a

end NavierStokes.Nonuniqueness.Shifted.Lower
