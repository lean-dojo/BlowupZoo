/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP27
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP27
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `16` to `23` of panel `27`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 27 16 20001 0xa3e75419f0ed3e51

vel_cross_node velKernel 27 17 20001 0x5890de6626aa3c40

vel_cross_node velKernel 27 18 20001 0xf7422eed04b558a6

vel_cross_node velKernel 27 19 20001 0xa79472f02782af33

vel_cross_node velKernel 27 20 20001 0x6006842e55571017

vel_cross_node velKernel 27 21 20001 0xd8db011a716028ca

vel_cross_node velKernel 27 22 20001 0x0e0daa40907e4898

vel_cross_node velKernel 27 23 20001 0xc327082323e24b81

end NavierStokes.Nonuniqueness.Shifted.Upper
