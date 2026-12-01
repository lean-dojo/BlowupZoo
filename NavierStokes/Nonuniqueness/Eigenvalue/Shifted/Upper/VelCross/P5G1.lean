/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP5
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP5
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `16` to `31` of panel `5`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 5 16 20001 0x94c658e0671af75d

vel_cross_node velKernel 5 17 20001 0xda7947ffd4c38c1e

vel_cross_node velKernel 5 18 20001 0x04391fb617e41750

vel_cross_node velKernel 5 19 20001 0x23071317598ac447

vel_cross_node velKernel 5 20 20001 0x17db131586a7b512

vel_cross_node velKernel 5 21 20001 0xabcc8ed48bf70d7f

vel_cross_node velKernel 5 22 20001 0x2e9d2db7a20836af

vel_cross_node velKernel 5 23 20001 0x6380c2d62c9dac20

vel_cross_node velKernel 5 24 20001 0x5015b2dd7fd146af

vel_cross_node velKernel 5 25 20001 0xde13e30b4962f685

vel_cross_node velKernel 5 26 20001 0x0b63d1c0586fed97

vel_cross_node velKernel 5 27 20001 0xb23ad762bf7e2645

vel_cross_node velKernel 5 28 20001 0xa23a986d3f3fec41

vel_cross_node velKernel 5 29 20001 0x7611975c7fd2bc5a

vel_cross_node velKernel 5 30 20001 0xd4ee52c35494c6bc

vel_cross_node velKernel 5 31 20001 0xfe699deae9e19dea

end NavierStokes.Nonuniqueness.Shifted.Upper
