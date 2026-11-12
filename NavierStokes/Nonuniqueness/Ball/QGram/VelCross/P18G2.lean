/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP18
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP18

/-!
# The cross kernel against the frozen velocities at nodes `16` to `23` of panel `18`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 18 16 20001 0x1aee93db52a01b02

vel_cross_node residualKernel 18 17 20001 0x5a2832483821246e

vel_cross_node residualKernel 18 18 20001 0x7f24ee6d9626d1b0

vel_cross_node residualKernel 18 19 20001 0x6feeef8b346f8918

vel_cross_node residualKernel 18 20 20001 0x313a3b47d1520d92

vel_cross_node residualKernel 18 21 20001 0x86a29726a9d455a7

vel_cross_node residualKernel 18 22 20001 0x47d6541487a2cc58

vel_cross_node residualKernel 18 23 20001 0x10b833fa3e735f4e

end NavierStokes.Nonuniqueness.Ball
