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
# The cross kernel against the frozen velocities at nodes `24` to `31` of panel `2`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 2 24 20001 0x5bae6e3903cbacd8

vel_cross_node residualKernel 2 25 20001 0x1d67072a70e1a22b

vel_cross_node residualKernel 2 26 20001 0xc3b665a96bab05f5

vel_cross_node residualKernel 2 27 20001 0xd88b504304774c1d

vel_cross_node residualKernel 2 28 20001 0x955882e0d736456f

vel_cross_node residualKernel 2 29 20001 0x611f9cb08923386e

vel_cross_node residualKernel 2 30 20001 0x3f4240fb814acade

vel_cross_node residualKernel 2 31 20001 0x59b2612bf2e82d6f

end NavierStokes.Nonuniqueness.Ball
