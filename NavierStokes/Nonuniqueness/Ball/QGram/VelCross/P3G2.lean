/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP3
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP3

/-!
# The cross kernel against the frozen velocities at nodes `16` to `23` of panel `3`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 3 16 20001 0x89451c01b1103f3e

vel_cross_node residualKernel 3 17 20001 0xdbb3f44bd8055f5f

vel_cross_node residualKernel 3 18 20001 0xf02271e5cfb2bb43

vel_cross_node residualKernel 3 19 20001 0xe453e65f411882fe

vel_cross_node residualKernel 3 20 20001 0x2aa08d0e9c779b77

vel_cross_node residualKernel 3 21 20001 0x863bd1590749d706

vel_cross_node residualKernel 3 22 20001 0x9f317c7b264bccf6

vel_cross_node residualKernel 3 23 20001 0x93bfa4954f408302

end NavierStokes.Nonuniqueness.Ball
