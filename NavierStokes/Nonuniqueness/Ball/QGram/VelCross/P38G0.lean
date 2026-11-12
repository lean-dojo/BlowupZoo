/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP38
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP38

/-!
# The cross kernel against the frozen velocities at nodes `0` to `7` of panel `38`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 38 0 20001 0x36a6e074f79842a6

vel_cross_node residualKernel 38 1 20001 0xe742214544a1ef2c

vel_cross_node residualKernel 38 2 20001 0xf6263b7190dda261

vel_cross_node residualKernel 38 3 20001 0xcedfaf544ed7318f

vel_cross_node residualKernel 38 4 20001 0x7bac06ec76621bfc

vel_cross_node residualKernel 38 5 20001 0x37bf848fd260f137

vel_cross_node residualKernel 38 6 20001 0x489794d02b3f6743

vel_cross_node residualKernel 38 7 20001 0xb0c2caeceb7da4f2

end NavierStokes.Nonuniqueness.Ball
