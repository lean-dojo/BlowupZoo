/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP10
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP10

/-!
# The cross kernel against the frozen velocities at nodes `8` to `15` of panel `10`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 10 8 20001 0x4fd9c1d9a7ce7389

vel_cross_node residualKernel 10 9 20001 0x8325a633431b4f0f

vel_cross_node residualKernel 10 10 20001 0x18418af01e28a025

vel_cross_node residualKernel 10 11 20001 0x0f9425e535cf2e35

vel_cross_node residualKernel 10 12 20001 0xb0a6b3bb739c3212

vel_cross_node residualKernel 10 13 20001 0xb28813cf246ed7f9

vel_cross_node residualKernel 10 14 20001 0x4376f6106d344017

vel_cross_node residualKernel 10 15 20001 0xbc1b299a829aaea7

end NavierStokes.Nonuniqueness.Ball
