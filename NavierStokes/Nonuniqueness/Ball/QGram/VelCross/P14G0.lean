/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP14
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP14

/-!
# The cross kernel against the frozen velocities at nodes `0` to `7` of panel `14`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 14 0 20001 0x83f4f2840542b2a0

vel_cross_node residualKernel 14 1 20001 0xc95fc6167979c8c7

vel_cross_node residualKernel 14 2 20001 0x4e083bc856956dbc

vel_cross_node residualKernel 14 3 20001 0x554a7678517d9834

vel_cross_node residualKernel 14 4 20001 0xb0e77497004fead7

vel_cross_node residualKernel 14 5 20001 0x629ac5a082f0299c

vel_cross_node residualKernel 14 6 20001 0xff6584f883892612

vel_cross_node residualKernel 14 7 20001 0x731e3d20f2835a6f

end NavierStokes.Nonuniqueness.Ball
