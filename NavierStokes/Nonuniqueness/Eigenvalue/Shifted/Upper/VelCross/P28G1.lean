/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP28
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP28
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `8` to `15` of panel `28`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 28 8 20001 0x00341ec461dce698

vel_cross_node velKernel 28 9 20001 0x44bdd43bbcd21839

vel_cross_node velKernel 28 10 20001 0x0ab01fc8a08bf013

vel_cross_node velKernel 28 11 20001 0x7128eed1c4397d84

vel_cross_node velKernel 28 12 20001 0x9ad128b943292a49

vel_cross_node velKernel 28 13 20001 0xa6632548277334fe

vel_cross_node velKernel 28 14 20001 0xda36f0e28182e2fa

vel_cross_node velKernel 28 15 20001 0x612bff443d439aeb

end NavierStokes.Nonuniqueness.Shifted.Upper
