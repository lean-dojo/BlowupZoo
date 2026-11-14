/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP20
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP20

/-!
# The cross kernel against the frozen velocities at nodes `24` to `31` of panel `20`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 20 24 20001 0x9fc01643dba8a7a7

vel_cross_node residualKernel 20 25 20001 0x9b08874b119fa0cf

vel_cross_node residualKernel 20 26 20001 0x2139c87067742201

vel_cross_node residualKernel 20 27 20001 0x18dac5df1e9dac1c

vel_cross_node residualKernel 20 28 20001 0x11f0b5a2e00efb4a

vel_cross_node residualKernel 20 29 20001 0x21f3dde0c18daae3

vel_cross_node residualKernel 20 30 20001 0xfbeca7137a8f142b

vel_cross_node residualKernel 20 31 20001 0x841b6e64defc3dfc

end NavierStokes.Nonuniqueness.Ball
