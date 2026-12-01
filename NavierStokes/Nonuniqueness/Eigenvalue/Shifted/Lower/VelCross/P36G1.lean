/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP36
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP36
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `16` to `31` of panel `36`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 36 16 20001 0x1964b3b2a9214880

vel_cross_node velKernel 36 17 20001 0x453e5367f71021f7

vel_cross_node velKernel 36 18 20001 0xfaf4d501f69f2d01

vel_cross_node velKernel 36 19 20001 0xb7b6086c727acf9f

vel_cross_node velKernel 36 20 20001 0x34d0a7a3fce8ddb3

vel_cross_node velKernel 36 21 20001 0x698cbb744b7cd5a6

vel_cross_node velKernel 36 22 20001 0x7ff23d437c4fc441

vel_cross_node velKernel 36 23 20001 0xee12e2a035e8d5a8

vel_cross_node velKernel 36 24 20001 0x7c8ff0623e8a3af4

vel_cross_node velKernel 36 25 20001 0x7d578c8d5020e176

vel_cross_node velKernel 36 26 20001 0xccda52f494e56f78

vel_cross_node velKernel 36 27 20001 0x21808b0acd918e4e

vel_cross_node velKernel 36 28 20001 0x237abf320c1f304a

vel_cross_node velKernel 36 29 20001 0xf81546315bd10a5b

vel_cross_node velKernel 36 30 20001 0xe8831c971e112e8a

vel_cross_node velKernel 36 31 20001 0xd4415db23cf9d422

end NavierStokes.Nonuniqueness.Shifted.Lower
