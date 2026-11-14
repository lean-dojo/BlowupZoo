/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP16
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP16

/-!
# The cross kernel against the frozen velocities at nodes `8` to `15` of panel `16`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 16 8 20001 0xa8720168fb16a272

vel_cross_node residualKernel 16 9 20001 0x6a767d6105347f7a

vel_cross_node residualKernel 16 10 20001 0x2144cd5b5831ab85

vel_cross_node residualKernel 16 11 20001 0x3e882a0d3a2c921d

vel_cross_node residualKernel 16 12 20001 0x881da04d221ec54c

vel_cross_node residualKernel 16 13 20001 0x4d5d1c06c70ef4d6

vel_cross_node residualKernel 16 14 20001 0x857a958d2f3fd74a

vel_cross_node residualKernel 16 15 20001 0x5a6313f2a5e777ef

end NavierStokes.Nonuniqueness.Ball
