/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP17
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP17
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `16` to `31` of panel `17`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 17 16 20001 0x2b4f5844cab4caa1

vel_cross_node velKernel 17 17 20001 0xc252be802fcbddf6

vel_cross_node velKernel 17 18 20001 0xad05e8df2c98f2b9

vel_cross_node velKernel 17 19 20001 0x54efc757541ce168

vel_cross_node velKernel 17 20 20001 0xa02a76f9c3089667

vel_cross_node velKernel 17 21 20001 0x0ebefd89dbee7867

vel_cross_node velKernel 17 22 20001 0x8110f4648a9bda40

vel_cross_node velKernel 17 23 20001 0xd65923bf862b98d3

vel_cross_node velKernel 17 24 20001 0x1c8a87c8c3e15e12

vel_cross_node velKernel 17 25 20001 0x453f6f62d240a28e

vel_cross_node velKernel 17 26 20001 0x7f5ed51fb530bf7a

vel_cross_node velKernel 17 27 20001 0x2e4d4992bc274cbd

vel_cross_node velKernel 17 28 20001 0x2bb71c13d41086a2

vel_cross_node velKernel 17 29 20001 0xd6caf449a8a091f4

vel_cross_node velKernel 17 30 20001 0x6403c909ffe00b14

vel_cross_node velKernel 17 31 20001 0xa2cf0cfe6ade3368

end NavierStokes.Nonuniqueness.Shifted.Upper
