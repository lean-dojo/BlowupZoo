/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP39
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP39

/-!
# The cross kernel against the frozen velocities at nodes `16` to `23` of panel `39`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 39 16 20001 0x132cea46d0e2284d

vel_cross_node residualKernel 39 17 20001 0xeabb8b4829123ebf

vel_cross_node residualKernel 39 18 20001 0xf5af2dff1afc0685

vel_cross_node residualKernel 39 19 20001 0x6276a4737787ed7f

vel_cross_node residualKernel 39 20 20001 0xabf263706f00b9e7

vel_cross_node residualKernel 39 21 20001 0xff09192148bf1e6d

vel_cross_node residualKernel 39 22 20001 0x2bac66618a338093

vel_cross_node residualKernel 39 23 20001 0xb8c4da87a1cb8bca

end NavierStokes.Nonuniqueness.Ball
