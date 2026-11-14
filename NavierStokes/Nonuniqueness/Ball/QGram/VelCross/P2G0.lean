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
# The cross kernel against the frozen velocities at nodes `0` to `7` of panel `2`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 2 0 20001 0x5c056db22fe82f6d

vel_cross_node residualKernel 2 1 20001 0x79b8b485e7909386

vel_cross_node residualKernel 2 2 20001 0x21d008dd30b54eb4

vel_cross_node residualKernel 2 3 20001 0x4af8b24e3e2934e8

vel_cross_node residualKernel 2 4 20001 0x3659addf493d66af

vel_cross_node residualKernel 2 5 20001 0x8125126203b6468d

vel_cross_node residualKernel 2 6 20001 0xf21f11d6d8931ffc

vel_cross_node residualKernel 2 7 20001 0xaa993f3a60247f57

end NavierStokes.Nonuniqueness.Ball
