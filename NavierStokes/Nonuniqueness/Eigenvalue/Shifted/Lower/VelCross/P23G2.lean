/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP23
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP23
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `16` to `23` of panel `23`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 23 16 20001 0x9186743138f27ffa

vel_cross_node velKernel 23 17 20001 0x2ed978c703e5834b

vel_cross_node velKernel 23 18 20001 0x307627b60e498faa

vel_cross_node velKernel 23 19 20001 0xea05a339dd8f6d5f

vel_cross_node velKernel 23 20 20001 0x0cada3cd67aa248c

vel_cross_node velKernel 23 21 20001 0x31ce041d6368ea06

vel_cross_node velKernel 23 22 20001 0xd64ae96564d5238f

vel_cross_node velKernel 23 23 20001 0x09bd5bdb0aff3717

end NavierStokes.Nonuniqueness.Shifted.Lower
