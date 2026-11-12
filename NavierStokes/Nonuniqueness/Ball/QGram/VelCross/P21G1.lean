/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP21
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP21

/-!
# The cross kernel against the frozen velocities at nodes `8` to `15` of panel `21`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 21 8 20001 0x194d52db628924d3

vel_cross_node residualKernel 21 9 20001 0xbc9b356979320e63

vel_cross_node residualKernel 21 10 20001 0x2d883546d91f334b

vel_cross_node residualKernel 21 11 20001 0x85eb33b180026aae

vel_cross_node residualKernel 21 12 20001 0x41dd6860b633d669

vel_cross_node residualKernel 21 13 20001 0x256c283a57cf7931

vel_cross_node residualKernel 21 14 20001 0x91170234caebe445

vel_cross_node residualKernel 21 15 20001 0x7158b9f34d4fbd2f

end NavierStokes.Nonuniqueness.Ball
