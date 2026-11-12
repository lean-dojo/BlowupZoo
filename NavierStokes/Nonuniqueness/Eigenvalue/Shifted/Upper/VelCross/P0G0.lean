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
# The cross kernel against the upper family's frozen velocities at nodes `0` to `7` of panel `0`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 0 0 20001 0x4a0f6d7678dc73c9

vel_cross_node velKernel 0 1 20001 0x6d8eb5c3e5c751a9

vel_cross_node velKernel 0 2 20001 0xc0f684aecae44634

vel_cross_node velKernel 0 3 20001 0xc0940f53c4ff2d33

vel_cross_node velKernel 0 4 20001 0x31c068aa34db6715

vel_cross_node velKernel 0 5 20001 0x5b7b8bba2a9491f9

vel_cross_node velKernel 0 6 20001 0x7296fe21b5e9f41e

vel_cross_node velKernel 0 7 20001 0x9bd7ed0864f2fb3f

end NavierStokes.Nonuniqueness.Shifted.Upper
