/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP37
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP37
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `16` to `31` of panel `37`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 37 16 20001 0x4bfb9c39571f7849

vel_cross_node velKernel 37 17 20001 0x8d05618be7168e91

vel_cross_node velKernel 37 18 20001 0xb60ac5bb96dcf9ad

vel_cross_node velKernel 37 19 20001 0x9d81647d0e368e01

vel_cross_node velKernel 37 20 20001 0x27ca459849062450

vel_cross_node velKernel 37 21 20001 0x3f57a8a329baccd9

vel_cross_node velKernel 37 22 20001 0xf24ac8a697654372

vel_cross_node velKernel 37 23 20001 0x9aba48a2f1814921

vel_cross_node velKernel 37 24 20001 0x421d77095beb78ed

vel_cross_node velKernel 37 25 20001 0x9f0f9768c948e50b

vel_cross_node velKernel 37 26 20001 0xc5924ad7e433cdbb

vel_cross_node velKernel 37 27 20001 0x0d85837994d833b2

vel_cross_node velKernel 37 28 20001 0x0962c9b21f89eb11

vel_cross_node velKernel 37 29 20001 0x457052ee1ddee13e

vel_cross_node velKernel 37 30 20001 0x96d956c3909c484b

vel_cross_node velKernel 37 31 20001 0x9e43952e14bb13cd

end NavierStokes.Nonuniqueness.Shifted.Upper
