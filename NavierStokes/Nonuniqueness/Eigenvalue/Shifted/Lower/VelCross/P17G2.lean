/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP17
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP17
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `16` to `23` of panel `17`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 17 16 20001 0x6d88fc8ed1f239eb

vel_cross_node velKernel 17 17 20001 0x57c7c0662b40095a

vel_cross_node velKernel 17 18 20001 0xfdb77be7f88018c5

vel_cross_node velKernel 17 19 20001 0x214a8bfcfe55b6ae

vel_cross_node velKernel 17 20 20001 0xbbf19fcd08c86c8c

vel_cross_node velKernel 17 21 20001 0x9ee20d254c9021e7

vel_cross_node velKernel 17 22 20001 0x76e0ed300a36506f

vel_cross_node velKernel 17 23 20001 0x7853406a662bb1e6

end NavierStokes.Nonuniqueness.Shifted.Lower
