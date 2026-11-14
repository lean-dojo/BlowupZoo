/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP37
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP37
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `0` to `7` of panel `37`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 37 0 20001 0xf98c9dc5590ef313

vel_cross_node velKernel 37 1 20001 0xde217916496e18f3

vel_cross_node velKernel 37 2 20001 0x10f2e4f9e3555513

vel_cross_node velKernel 37 3 20001 0x8804fc5a6fec4906

vel_cross_node velKernel 37 4 20001 0xf2f7b2cd8d102793

vel_cross_node velKernel 37 5 20001 0x40b918f07140b99a

vel_cross_node velKernel 37 6 20001 0x58e1ffa21ac1593b

vel_cross_node velKernel 37 7 20001 0x58edd9406c1694be

end NavierStokes.Nonuniqueness.Shifted.Upper
