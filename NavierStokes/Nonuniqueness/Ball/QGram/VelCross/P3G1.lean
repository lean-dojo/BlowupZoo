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
# The cross kernel against the frozen velocities at nodes `8` to `15` of panel `3`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 3 8 20001 0x82beb32ff3129817

vel_cross_node residualKernel 3 9 20001 0x848bc58a4ba97528

vel_cross_node residualKernel 3 10 20001 0x2c96cc1f57a085c5

vel_cross_node residualKernel 3 11 20001 0xf2e0e433f65ff9b4

vel_cross_node residualKernel 3 12 20001 0x7770c0edeb277767

vel_cross_node residualKernel 3 13 20001 0x340b18728e97d590

vel_cross_node residualKernel 3 14 20001 0x9aadd40f68f0ad2b

vel_cross_node residualKernel 3 15 20001 0xc95c1c230d737c34

end NavierStokes.Nonuniqueness.Ball
