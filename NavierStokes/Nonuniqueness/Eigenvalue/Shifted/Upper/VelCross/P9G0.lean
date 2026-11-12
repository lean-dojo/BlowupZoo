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
# The cross kernel against the upper family's frozen velocities at nodes `0` to `7` of panel `9`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 9 0 20001 0xf051cd42615775aa

vel_cross_node velKernel 9 1 20001 0x6747f3ace0ab2cdf

vel_cross_node velKernel 9 2 20001 0x9db125fd3d538768

vel_cross_node velKernel 9 3 20001 0x2d217e509f387436

vel_cross_node velKernel 9 4 20001 0x3ac8ab4476bcf078

vel_cross_node velKernel 9 5 20001 0x40e075eff072c723

vel_cross_node velKernel 9 6 20001 0xf37223a2771af1dc

vel_cross_node velKernel 9 7 20001 0x98321001d9348539

end NavierStokes.Nonuniqueness.Shifted.Upper
