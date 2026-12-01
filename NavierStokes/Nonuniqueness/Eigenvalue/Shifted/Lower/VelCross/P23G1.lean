/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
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
# The cross kernel against the lower family's frozen velocities at nodes `16` to `31` of panel `23`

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

vel_cross_node velKernel 23 24 20001 0xb2bf79e891d6caf3

vel_cross_node velKernel 23 25 20001 0x099ebe4e676277e8

vel_cross_node velKernel 23 26 20001 0xd42a5ee784d6d3a2

vel_cross_node velKernel 23 27 20001 0x87c7f04215fe67af

vel_cross_node velKernel 23 28 20001 0x393417d40620dbdf

vel_cross_node velKernel 23 29 20001 0x15a09ae016b0111e

vel_cross_node velKernel 23 30 20001 0x7cf344a3b9c6e0eb

vel_cross_node velKernel 23 31 20001 0x4260ce3a59897498

end NavierStokes.Nonuniqueness.Shifted.Lower
