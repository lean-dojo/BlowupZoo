/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP12
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP12
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `24` to `31` of panel `12`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 12 24 20001 0x2b94efa2eb6f2cd5

vel_cross_node velKernel 12 25 20001 0x48979f824848e558

vel_cross_node velKernel 12 26 20001 0xe670b396788936c2

vel_cross_node velKernel 12 27 20001 0x42f1e83d73a8d87e

vel_cross_node velKernel 12 28 20001 0x8948864799556ba4

vel_cross_node velKernel 12 29 20001 0xa058026830073909

vel_cross_node velKernel 12 30 20001 0x217a7fe488f3aa8e

vel_cross_node velKernel 12 31 20001 0x18d787db720d7da8

end NavierStokes.Nonuniqueness.Shifted.Upper
