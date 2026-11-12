/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP5
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP5
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `24` to `31` of panel `5`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 5 24 20001 0x5015b2dd7fd146af

vel_cross_node velKernel 5 25 20001 0xde13e30b4962f685

vel_cross_node velKernel 5 26 20001 0x0b63d1c0586fed97

vel_cross_node velKernel 5 27 20001 0xb23ad762bf7e2645

vel_cross_node velKernel 5 28 20001 0xa23a986d3f3fec41

vel_cross_node velKernel 5 29 20001 0x7611975c7fd2bc5a

vel_cross_node velKernel 5 30 20001 0xd4ee52c35494c6bc

vel_cross_node velKernel 5 31 20001 0xfe699deae9e19dea

end NavierStokes.Nonuniqueness.Shifted.Upper
