/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP29
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP29

/-!
# The cross kernel against the frozen velocities at nodes `0` to `7` of panel `29`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 29 0 20001 0x4df4cccaee4f40ba

vel_cross_node residualKernel 29 1 20001 0x364624e3956e1a60

vel_cross_node residualKernel 29 2 20001 0xc62ae6549ef90721

vel_cross_node residualKernel 29 3 20001 0x69bccc6b2a85f796

vel_cross_node residualKernel 29 4 20001 0xca7b6e05953f1654

vel_cross_node residualKernel 29 5 20001 0x8039483493629b9c

vel_cross_node residualKernel 29 6 20001 0xbf5f30bd8071bb21

vel_cross_node residualKernel 29 7 20001 0x3e850855c480525a

end NavierStokes.Nonuniqueness.Ball
