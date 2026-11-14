/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP33
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP33

/-!
# The cross kernel against the frozen velocities at nodes `8` to `15` of panel `33`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 33 8 20001 0x1a109656c495b4f6

vel_cross_node residualKernel 33 9 20001 0x79878f82659e5365

vel_cross_node residualKernel 33 10 20001 0x2dbd2e907e9587d3

vel_cross_node residualKernel 33 11 20001 0x3ac7ca79e83d7a0a

vel_cross_node residualKernel 33 12 20001 0x8c13096558495783

vel_cross_node residualKernel 33 13 20001 0xae29bba40468c29e

vel_cross_node residualKernel 33 14 20001 0xae711069ffcba2a9

vel_cross_node residualKernel 33 15 20001 0x05c751f76da65590

end NavierStokes.Nonuniqueness.Ball
