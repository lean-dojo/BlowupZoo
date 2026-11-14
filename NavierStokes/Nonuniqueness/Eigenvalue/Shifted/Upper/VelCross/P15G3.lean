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
# The cross kernel against the upper family's frozen velocities at nodes `24` to `31` of panel `15`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 15 24 20001 0x1d677d4d42393bf6

vel_cross_node velKernel 15 25 20001 0x47ceebe31a6de416

vel_cross_node velKernel 15 26 20001 0x3a352ced269b7bc4

vel_cross_node velKernel 15 27 20001 0x40ff38b3330ea8bc

vel_cross_node velKernel 15 28 20001 0xe93de51e96b3fd98

vel_cross_node velKernel 15 29 20001 0x3562c3cea9f7165d

vel_cross_node velKernel 15 30 20001 0x6f428f03ac3517e2

vel_cross_node velKernel 15 31 20001 0xf0e33cd15a348828

end NavierStokes.Nonuniqueness.Shifted.Upper
