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
# The cross kernel against the frozen velocities at nodes `8` to `15` of panel `38`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 38 8 20001 0x271041e221cc8d7a

vel_cross_node residualKernel 38 9 20001 0xa942ba76de59f07b

vel_cross_node residualKernel 38 10 20001 0xab6ece8731457411

vel_cross_node residualKernel 38 11 20001 0x676969a923de02c8

vel_cross_node residualKernel 38 12 20001 0x8a194e2f493c6019

vel_cross_node residualKernel 38 13 20001 0x3c846600e9d8e129

vel_cross_node residualKernel 38 14 20001 0x843ddbc55e4f9f68

vel_cross_node residualKernel 38 15 20001 0x41a04b58394d6fb8

end NavierStokes.Nonuniqueness.Ball
