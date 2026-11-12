/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP1
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `0` to `7` of panel `1`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 1 0 20001 0x9b74b19d39c531b9

vel_cross_node velKernel 1 1 20001 0x52c0d27ecd60a882

vel_cross_node velKernel 1 2 20001 0x57b01285f49cc862

vel_cross_node velKernel 1 3 20001 0x1c6664c6ec5bff30

vel_cross_node velKernel 1 4 20001 0x466aca01ca9f1412

vel_cross_node velKernel 1 5 20001 0xf12916c4e51d4313

vel_cross_node velKernel 1 6 20001 0x6b04b82f4ffefd2c

vel_cross_node velKernel 1 7 20001 0x61ba6f2951e365be

end NavierStokes.Nonuniqueness.Shifted.Upper
