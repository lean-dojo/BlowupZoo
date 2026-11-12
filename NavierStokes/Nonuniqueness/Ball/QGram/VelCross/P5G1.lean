/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP5
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP5

/-!
# The cross kernel against the frozen velocities at nodes `8` to `15` of panel `5`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 5 8 20001 0x066ea571c093aeea

vel_cross_node residualKernel 5 9 20001 0x89c032cab083e4ab

vel_cross_node residualKernel 5 10 20001 0x25b4e336c3df738a

vel_cross_node residualKernel 5 11 20001 0x46f51642a2d78428

vel_cross_node residualKernel 5 12 20001 0xfc0517b2802506a3

vel_cross_node residualKernel 5 13 20001 0x1e61ed18de326761

vel_cross_node residualKernel 5 14 20001 0xa09674063ef6aff6

vel_cross_node residualKernel 5 15 20001 0x47b6b3b7991ccb49

end NavierStokes.Nonuniqueness.Ball
