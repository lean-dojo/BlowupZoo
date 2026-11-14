/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP30
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP30

/-!
# The cross kernel against the frozen velocities at nodes `24` to `31` of panel `30`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 30 24 20001 0x9a55e8b1946b52bf

vel_cross_node residualKernel 30 25 20001 0x3fe26ecc40fb313c

vel_cross_node residualKernel 30 26 20001 0xd296740bd98935e3

vel_cross_node residualKernel 30 27 20001 0xd91b5e00ed000881

vel_cross_node residualKernel 30 28 20001 0x0a242e4a07ecdb03

vel_cross_node residualKernel 30 29 20001 0x131cafaf2b0e0ceb

vel_cross_node residualKernel 30 30 20001 0xb5d08e6a5013c587

vel_cross_node residualKernel 30 31 20001 0x784238a7802afa84

end NavierStokes.Nonuniqueness.Ball
