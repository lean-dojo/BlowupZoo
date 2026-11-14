/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP2
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP2

/-!
# The cross kernel against the frozen velocities at nodes `8` to `15` of panel `2`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 2 8 20001 0x880cfe181b16987f

vel_cross_node residualKernel 2 9 20001 0x3e26c4dde82fad80

vel_cross_node residualKernel 2 10 20001 0x254711e24633b0cb

vel_cross_node residualKernel 2 11 20001 0x24c599f1c569a947

vel_cross_node residualKernel 2 12 20001 0xb01884506f91fe44

vel_cross_node residualKernel 2 13 20001 0x0f772fd762dac105

vel_cross_node residualKernel 2 14 20001 0x0a40f66483c0ed2f

vel_cross_node residualKernel 2 15 20001 0x284f8915d363c1f3

end NavierStokes.Nonuniqueness.Ball
