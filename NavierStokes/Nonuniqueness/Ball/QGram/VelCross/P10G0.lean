/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP10
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP10

/-!
# The cross kernel against the frozen velocities at nodes `0` to `15` of panel `10`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 10 0 20001 0xa772a68e43ffe189

vel_cross_node residualKernel 10 1 20001 0xea2bc0b1bc678027

vel_cross_node residualKernel 10 2 20001 0x7becdeee9c6b4fd3

vel_cross_node residualKernel 10 3 20001 0x6f72df3893b645b5

vel_cross_node residualKernel 10 4 20001 0x0ab074b0d5d9f58f

vel_cross_node residualKernel 10 5 20001 0xb4cf6391d1af6a39

vel_cross_node residualKernel 10 6 20001 0xc53986e3bd39e798

vel_cross_node residualKernel 10 7 20001 0x8b40c7a0acd6171c

vel_cross_node residualKernel 10 8 20001 0x4fd9c1d9a7ce7389

vel_cross_node residualKernel 10 9 20001 0x8325a633431b4f0f

vel_cross_node residualKernel 10 10 20001 0x18418af01e28a025

vel_cross_node residualKernel 10 11 20001 0x0f9425e535cf2e35

vel_cross_node residualKernel 10 12 20001 0xb0a6b3bb739c3212

vel_cross_node residualKernel 10 13 20001 0xb28813cf246ed7f9

vel_cross_node residualKernel 10 14 20001 0x4376f6106d344017

vel_cross_node residualKernel 10 15 20001 0xbc1b299a829aaea7

end NavierStokes.Nonuniqueness.Ball
