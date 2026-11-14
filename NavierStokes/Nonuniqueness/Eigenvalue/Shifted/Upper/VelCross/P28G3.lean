/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP28
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP28
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `24` to `31` of panel `28`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 28 24 20001 0xd0344f0f279162d3

vel_cross_node velKernel 28 25 20001 0x746fafb1c9b422ac

vel_cross_node velKernel 28 26 20001 0x6b9c11d6ce9cf9c8

vel_cross_node velKernel 28 27 20001 0x7dbccb6604476478

vel_cross_node velKernel 28 28 20001 0xd157e4b028a0adcd

vel_cross_node velKernel 28 29 20001 0x7d3c70d405c41ce8

vel_cross_node velKernel 28 30 20001 0x99c20c209bce8d99

vel_cross_node velKernel 28 31 20001 0xbc7794bf4dba0293

end NavierStokes.Nonuniqueness.Shifted.Upper
