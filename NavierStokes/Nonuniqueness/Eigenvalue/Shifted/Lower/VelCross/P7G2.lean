/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP7
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP7
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `16` to `23` of panel `7`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 7 16 20001 0x8370ff1a31088c51

vel_cross_node velKernel 7 17 20001 0xf9598b628d12a65e

vel_cross_node velKernel 7 18 20001 0x3154d7a9bd0a3dd6

vel_cross_node velKernel 7 19 20001 0xda0524a682108476

vel_cross_node velKernel 7 20 20001 0x5ae97a2717b05ac5

vel_cross_node velKernel 7 21 20001 0xdbf75c851eeaee2b

vel_cross_node velKernel 7 22 20001 0xd2ba3ea059455575

vel_cross_node velKernel 7 23 20001 0x89b76d8b9b128351

end NavierStokes.Nonuniqueness.Shifted.Lower
