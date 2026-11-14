/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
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
# The cross kernel against the upper family's frozen velocities at nodes `24` to `31` of panel `20`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 20 24 20001 0xb87e2dc8eefdd927

vel_cross_node velKernel 20 25 20001 0x910a49622799b7a0

vel_cross_node velKernel 20 26 20001 0x7f5f4643f4b9843b

vel_cross_node velKernel 20 27 20001 0xaea57b0cfa4681a3

vel_cross_node velKernel 20 28 20001 0xcef7918c1212f629

vel_cross_node velKernel 20 29 20001 0xe09b5bfb6b418fd6

vel_cross_node velKernel 20 30 20001 0xaf82d17d432077f3

vel_cross_node velKernel 20 31 20001 0xfb86dfab12fb7265

end NavierStokes.Nonuniqueness.Shifted.Upper
