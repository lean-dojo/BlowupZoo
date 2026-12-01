/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP38
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP38
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `0` to `15` of panel `38`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 38 0 20001 0x9d9b6ca3589da960

vel_cross_node velKernel 38 1 20001 0xb341472d186df297

vel_cross_node velKernel 38 2 20001 0x7c3e3a19e583a31f

vel_cross_node velKernel 38 3 20001 0xa8fdb89af7bd76bd

vel_cross_node velKernel 38 4 20001 0x49facba361912c0a

vel_cross_node velKernel 38 5 20001 0xe8f7917576cd44da

vel_cross_node velKernel 38 6 20001 0xc734a8ec87a3608c

vel_cross_node velKernel 38 7 20001 0x15004af7afd62baa

vel_cross_node velKernel 38 8 20001 0x7704a512322eb55f

vel_cross_node velKernel 38 9 20001 0x9760ee35d9bf8bfc

vel_cross_node velKernel 38 10 20001 0x656c5a7771040645

vel_cross_node velKernel 38 11 20001 0x8bac899d2311ec13

vel_cross_node velKernel 38 12 20001 0x602ec6419dcade2b

vel_cross_node velKernel 38 13 20001 0xa2ed6f5ff3215d21

vel_cross_node velKernel 38 14 20001 0x2d82d1d52fa106e8

vel_cross_node velKernel 38 15 20001 0xc3805c4bec5e259c

end NavierStokes.Nonuniqueness.Shifted.Upper
