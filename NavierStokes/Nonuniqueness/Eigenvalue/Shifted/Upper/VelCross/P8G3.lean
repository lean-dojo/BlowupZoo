/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP8
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP8
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `24` to `31` of panel `8`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 8 24 20001 0x2aa3aa12e8bb8d3f

vel_cross_node velKernel 8 25 20001 0xac375ac4ad6b4967

vel_cross_node velKernel 8 26 20001 0x4a01e0ebbf6cdadb

vel_cross_node velKernel 8 27 20001 0x12d22b6eec243cf4

vel_cross_node velKernel 8 28 20001 0x027d68457b7c2000

vel_cross_node velKernel 8 29 20001 0xe0199cdff62e7711

vel_cross_node velKernel 8 30 20001 0x4eb96961133fa8be

vel_cross_node velKernel 8 31 20001 0x65bf3102b1c002b7

end NavierStokes.Nonuniqueness.Shifted.Upper
