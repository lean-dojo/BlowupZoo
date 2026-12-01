/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP14
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP14

/-!
# The cross kernel against the frozen velocities at nodes `16` to `31` of panel `14`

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

vel_cross_node residualKernel 14 24 20001 0x1e245e8c51a7435c

vel_cross_node residualKernel 14 25 20001 0xdc95ab5ac5cdb50c

vel_cross_node residualKernel 14 26 20001 0x696fee5b2a78e9e2

vel_cross_node residualKernel 14 27 20001 0x0a469960a49aaba7

vel_cross_node residualKernel 14 28 20001 0xb6b7a047873a9a67

vel_cross_node residualKernel 14 29 20001 0xcabcd8e38369de44

vel_cross_node residualKernel 14 30 20001 0xb8be54d916209e43

vel_cross_node residualKernel 14 31 20001 0x262f514f1757aa13

end NavierStokes.Nonuniqueness.Ball
