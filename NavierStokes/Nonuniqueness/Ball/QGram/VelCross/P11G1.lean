/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP11
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP11

/-!
# The cross kernel against the frozen velocities at nodes `8` to `15` of panel `11`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 11 8 20001 0x84af4ac96e60984a

vel_cross_node residualKernel 11 9 20001 0x40b9900d9b8fa342

vel_cross_node residualKernel 11 10 20001 0x1b18d581ed4ddff6

vel_cross_node residualKernel 11 11 20001 0xbffed3f35c7dca44

vel_cross_node residualKernel 11 12 20001 0x91a3f98e2bbc212e

vel_cross_node residualKernel 11 13 20001 0x7cbe52d5ce49b51f

vel_cross_node residualKernel 11 14 20001 0x9aa42be851b9b883

vel_cross_node residualKernel 11 15 20001 0xf737430e28a90039

end NavierStokes.Nonuniqueness.Ball
