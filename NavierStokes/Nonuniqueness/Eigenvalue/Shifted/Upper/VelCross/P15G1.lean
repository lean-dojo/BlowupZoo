/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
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
# The cross kernel against the upper family's frozen velocities at nodes `16` to `31` of panel `15`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 15 16 20001 0x3c7ecbebcd794911

vel_cross_node velKernel 15 17 20001 0xd172e52f2c9ebe71

vel_cross_node velKernel 15 18 20001 0x99e03ac72f27d312

vel_cross_node velKernel 15 19 20001 0xb6113234ae3e9866

vel_cross_node velKernel 15 20 20001 0xb7890f670fe3a906

vel_cross_node velKernel 15 21 20001 0x5802377e27450c9f

vel_cross_node velKernel 15 22 20001 0x5803c9a587f840f9

vel_cross_node velKernel 15 23 20001 0x472cb61797883e36

vel_cross_node velKernel 15 24 20001 0x1d677d4d42393bf6

vel_cross_node velKernel 15 25 20001 0x47ceebe31a6de416

vel_cross_node velKernel 15 26 20001 0x3a352ced269b7bc4

vel_cross_node velKernel 15 27 20001 0x40ff38b3330ea8bc

vel_cross_node velKernel 15 28 20001 0xe93de51e96b3fd98

vel_cross_node velKernel 15 29 20001 0x3562c3cea9f7165d

vel_cross_node velKernel 15 30 20001 0x6f428f03ac3517e2

vel_cross_node velKernel 15 31 20001 0xf0e33cd15a348828

end NavierStokes.Nonuniqueness.Shifted.Upper
