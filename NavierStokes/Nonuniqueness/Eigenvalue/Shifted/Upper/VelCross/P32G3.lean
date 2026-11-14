/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP32
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP32
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `24` to `31` of panel `32`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 32 24 20001 0xf581d578c0d5ae55

vel_cross_node velKernel 32 25 20001 0xf7892757f145ab19

vel_cross_node velKernel 32 26 20001 0x6b88edef1f5061fb

vel_cross_node velKernel 32 27 20001 0xf7361f811ab643eb

vel_cross_node velKernel 32 28 20001 0x108d4de7756d33c0

vel_cross_node velKernel 32 29 20001 0x4eca7ed8ba4fda1c

vel_cross_node velKernel 32 30 20001 0x9a1f2fa5caf40e48

vel_cross_node velKernel 32 31 20001 0x00fa5c3ace12aea7

end NavierStokes.Nonuniqueness.Shifted.Upper
