/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP16
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP16

/-!
# The cross kernel against the frozen velocities at nodes `16` to `23` of panel `16`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 16 16 20001 0x141957109921fee9

vel_cross_node residualKernel 16 17 20001 0x21d47ee468db2079

vel_cross_node residualKernel 16 18 20001 0x49a410f456d91b15

vel_cross_node residualKernel 16 19 20001 0x6aa8a45d999e342b

vel_cross_node residualKernel 16 20 20001 0xbb6f968577215f70

vel_cross_node residualKernel 16 21 20001 0xd0329a48a77366dd

vel_cross_node residualKernel 16 22 20001 0xcaa7f9e50d63e759

vel_cross_node residualKernel 16 23 20001 0x204220bc2eb0bb38

end NavierStokes.Nonuniqueness.Ball
