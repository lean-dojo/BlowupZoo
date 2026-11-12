/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP36
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP36
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `16` to `23` of panel `36`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 36 16 20001 0x1964b3b2a9214880

vel_cross_node velKernel 36 17 20001 0x453e5367f71021f7

vel_cross_node velKernel 36 18 20001 0xfaf4d501f69f2d01

vel_cross_node velKernel 36 19 20001 0xb7b6086c727acf9f

vel_cross_node velKernel 36 20 20001 0x34d0a7a3fce8ddb3

vel_cross_node velKernel 36 21 20001 0x698cbb744b7cd5a6

vel_cross_node velKernel 36 22 20001 0x7ff23d437c4fc441

vel_cross_node velKernel 36 23 20001 0xee12e2a035e8d5a8

end NavierStokes.Nonuniqueness.Shifted.Lower
