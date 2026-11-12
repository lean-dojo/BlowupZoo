/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP27
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP27
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `24` to `31` of panel `27`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 27 24 20001 0x52a4e0ddd88ef3fc

vel_cross_node velKernel 27 25 20001 0x894852dd3b292b28

vel_cross_node velKernel 27 26 20001 0x9a82f7ed27aa1ff9

vel_cross_node velKernel 27 27 20001 0xd1f4f5bd4dff4433

vel_cross_node velKernel 27 28 20001 0x758fe76ae7869846

vel_cross_node velKernel 27 29 20001 0x775d1b4e4b27a1e0

vel_cross_node velKernel 27 30 20001 0x880d592448920433

vel_cross_node velKernel 27 31 20001 0x021d4a100d60f96b

end NavierStokes.Nonuniqueness.Shifted.Lower
