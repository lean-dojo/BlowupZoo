/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP20
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP20
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `16` to `31` of panel `20`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 20 16 20001 0x753216fba4117e9b

vel_cross_node velKernel 20 17 20001 0xfd3df32166eb3746

vel_cross_node velKernel 20 18 20001 0x066875756415c854

vel_cross_node velKernel 20 19 20001 0xba1dbc7e492cbb9e

vel_cross_node velKernel 20 20 20001 0xe38cfa3254f1f409

vel_cross_node velKernel 20 21 20001 0x734b64095378f34d

vel_cross_node velKernel 20 22 20001 0x67bdc54aac3d2a62

vel_cross_node velKernel 20 23 20001 0xc40a2472b5ae9f32

vel_cross_node velKernel 20 24 20001 0xb87e2dc8eefdd927

vel_cross_node velKernel 20 25 20001 0x910a49622799b7a0

vel_cross_node velKernel 20 26 20001 0x7f5f4643f4b9843b

vel_cross_node velKernel 20 27 20001 0xaea57b0cfa4681a3

vel_cross_node velKernel 20 28 20001 0xcef7918c1212f629

vel_cross_node velKernel 20 29 20001 0xe09b5bfb6b418fd6

vel_cross_node velKernel 20 30 20001 0xaf82d17d432077f3

vel_cross_node velKernel 20 31 20001 0xfb86dfab12fb7265

end NavierStokes.Nonuniqueness.Shifted.Upper
