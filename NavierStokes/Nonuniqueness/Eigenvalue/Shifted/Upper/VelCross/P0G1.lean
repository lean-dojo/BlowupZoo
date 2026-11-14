/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP0
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `8` to `15` of panel `0`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 0 8 20001 0x710428ab592cf391

vel_cross_node velKernel 0 9 20001 0x6d5e111f0e13b1de

vel_cross_node velKernel 0 10 20001 0x1d50680b0519235f

vel_cross_node velKernel 0 11 20001 0x469db16c8c098b1e

vel_cross_node velKernel 0 12 20001 0x7de917b499a16e5e

vel_cross_node velKernel 0 13 20001 0x3227f9c98cf3813c

vel_cross_node velKernel 0 14 20001 0x1277567a0386b606

vel_cross_node velKernel 0 15 20001 0x019029931276de59

end NavierStokes.Nonuniqueness.Shifted.Upper
