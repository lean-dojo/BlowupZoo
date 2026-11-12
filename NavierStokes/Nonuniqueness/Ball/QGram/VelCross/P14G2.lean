/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP14
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP14

/-!
# The cross kernel against the frozen velocities at nodes `16` to `23` of panel `14`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 14 16 20001 0x972eee5abfefad92

vel_cross_node residualKernel 14 17 20001 0xabb7f1f41c28050b

vel_cross_node residualKernel 14 18 20001 0x7da0e359ca68a947

vel_cross_node residualKernel 14 19 20001 0x6f4b659b123ff0c9

vel_cross_node residualKernel 14 20 20001 0xb4e525833b8f1f50

vel_cross_node residualKernel 14 21 20001 0x6b9c97dce1690f22

vel_cross_node residualKernel 14 22 20001 0x87d5630fdc79a18f

vel_cross_node residualKernel 14 23 20001 0x26abfd7574d86106

end NavierStokes.Nonuniqueness.Ball
