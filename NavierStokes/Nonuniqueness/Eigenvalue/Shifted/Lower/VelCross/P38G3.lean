/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP38
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP38
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `24` to `31` of panel `38`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 38 24 20001 0x9d2107c2617ba739

vel_cross_node velKernel 38 25 20001 0xb70da4b2b93fa047

vel_cross_node velKernel 38 26 20001 0x6093d561a5eaa2b9

vel_cross_node velKernel 38 27 20001 0xb4a13270824eb349

vel_cross_node velKernel 38 28 20001 0x1fe9d0460ab91705

vel_cross_node velKernel 38 29 20001 0x1bcb537656ca8671

vel_cross_node velKernel 38 30 20001 0x7cebe45696067398

vel_cross_node velKernel 38 31 20001 0xe65d86fa22a1f981

end NavierStokes.Nonuniqueness.Shifted.Lower
