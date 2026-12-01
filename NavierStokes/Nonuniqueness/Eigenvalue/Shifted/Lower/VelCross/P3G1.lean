/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP3
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP3
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `16` to `31` of panel `3`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 3 16 20001 0x2ba50da777d98844

vel_cross_node velKernel 3 17 20001 0x711ab139f98487fa

vel_cross_node velKernel 3 18 20001 0x176f2b4d4904e067

vel_cross_node velKernel 3 19 20001 0x2ee5ba9f78052de6

vel_cross_node velKernel 3 20 20001 0x53d7c5be79f5699d

vel_cross_node velKernel 3 21 20001 0x5eafb8b8e35affa9

vel_cross_node velKernel 3 22 20001 0xd2497dc9226695a4

vel_cross_node velKernel 3 23 20001 0x64ed5daf14387cea

vel_cross_node velKernel 3 24 20001 0x7e85101980dc2d61

vel_cross_node velKernel 3 25 20001 0xd364236bb731d2ed

vel_cross_node velKernel 3 26 20001 0xd654e8eedb4b1799

vel_cross_node velKernel 3 27 20001 0xa0491727eac0529c

vel_cross_node velKernel 3 28 20001 0xea30f343d7566d1d

vel_cross_node velKernel 3 29 20001 0x8f5ee546abcc3a34

vel_cross_node velKernel 3 30 20001 0x6de49718d787e2e0

vel_cross_node velKernel 3 31 20001 0x13ff9ef1764194e0

end NavierStokes.Nonuniqueness.Shifted.Lower
