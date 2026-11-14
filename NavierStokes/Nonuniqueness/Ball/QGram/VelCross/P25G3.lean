/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP25
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP25

/-!
# The cross kernel against the frozen velocities at nodes `24` to `31` of panel `25`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 25 24 20001 0xb33613d5c77e1e42

vel_cross_node residualKernel 25 25 20001 0xa2191c5216c9cc91

vel_cross_node residualKernel 25 26 20001 0x5df2a35ad2d10d1b

vel_cross_node residualKernel 25 27 20001 0x9495ad48f50719a2

vel_cross_node residualKernel 25 28 20001 0x420e95221530600c

vel_cross_node residualKernel 25 29 20001 0xb8e5488c07c60302

vel_cross_node residualKernel 25 30 20001 0xe45630ae1284fba3

vel_cross_node residualKernel 25 31 20001 0xe57d541f298fbfea

end NavierStokes.Nonuniqueness.Ball
