/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP15
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP15
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `0` to `7` of panel `15`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 15 0 20001 0x2240b729681ba89f

vel_cross_node velKernel 15 1 20001 0x213bd921c89560f8

vel_cross_node velKernel 15 2 20001 0x26ec7b92b60356a0

vel_cross_node velKernel 15 3 20001 0xefd916081b6d9c1b

vel_cross_node velKernel 15 4 20001 0x04655755ff57ee5b

vel_cross_node velKernel 15 5 20001 0xa93322d7e6efc8d6

vel_cross_node velKernel 15 6 20001 0xb917d538303fbd39

vel_cross_node velKernel 15 7 20001 0x02db4fbc24e3410f

end NavierStokes.Nonuniqueness.Shifted.Upper
