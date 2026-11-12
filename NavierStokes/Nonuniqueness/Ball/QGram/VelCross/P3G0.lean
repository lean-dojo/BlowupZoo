/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP3
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP3

/-!
# The cross kernel against the frozen velocities at nodes `0` to `7` of panel `3`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 3 0 20001 0xa1492fce7f29a4a5

vel_cross_node residualKernel 3 1 20001 0x1a880cd1a5a271d4

vel_cross_node residualKernel 3 2 20001 0x6c7520197bec2c48

vel_cross_node residualKernel 3 3 20001 0x94741d5c7e001f86

vel_cross_node residualKernel 3 4 20001 0x0052a12c6c93e432

vel_cross_node residualKernel 3 5 20001 0x6c8a6cdd7051b06b

vel_cross_node residualKernel 3 6 20001 0x5a5f5a05bbdc134d

vel_cross_node residualKernel 3 7 20001 0x7616253f32700486

end NavierStokes.Nonuniqueness.Ball
