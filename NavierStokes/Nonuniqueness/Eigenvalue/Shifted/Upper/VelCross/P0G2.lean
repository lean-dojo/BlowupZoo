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
# The cross kernel against the upper family's frozen velocities at nodes `16` to `23` of panel `0`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 0 16 20001 0xa2353e84c894b0bc

vel_cross_node velKernel 0 17 20001 0x3d159ad91bf6f132

vel_cross_node velKernel 0 18 20001 0x9c4303d5b6edb133

vel_cross_node velKernel 0 19 20001 0x7b9e51a709af96c7

vel_cross_node velKernel 0 20 20001 0x91239a80ad9b2437

vel_cross_node velKernel 0 21 20001 0x6c52ca93cc2e1f95

vel_cross_node velKernel 0 22 20001 0xa368cc147576012e

vel_cross_node velKernel 0 23 20001 0x45f892470dcf1b7c

end NavierStokes.Nonuniqueness.Shifted.Upper
