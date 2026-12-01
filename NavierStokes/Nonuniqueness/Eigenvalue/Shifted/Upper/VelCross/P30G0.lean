/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP30
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP30
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `0` to `15` of panel `30`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 30 0 20001 0x3a3b49ae23918203

vel_cross_node velKernel 30 1 20001 0x9241b8c92a2105ca

vel_cross_node velKernel 30 2 20001 0xdb8e87c58d5e2744

vel_cross_node velKernel 30 3 20001 0x4abc543bfd6e03bd

vel_cross_node velKernel 30 4 20001 0x6d646711a35db0d1

vel_cross_node velKernel 30 5 20001 0x890b9c52864ba729

vel_cross_node velKernel 30 6 20001 0x0aa7dd29eeb9f83c

vel_cross_node velKernel 30 7 20001 0x5ccbd1fed6000de9

vel_cross_node velKernel 30 8 20001 0x7d4d186c90ad2cf5

vel_cross_node velKernel 30 9 20001 0x2b44b46145fa1869

vel_cross_node velKernel 30 10 20001 0x441e8b323a9e61b9

vel_cross_node velKernel 30 11 20001 0xc0c1587ac68a7a1c

vel_cross_node velKernel 30 12 20001 0x80817f2405c2b8c6

vel_cross_node velKernel 30 13 20001 0x39e410b2f50ae73f

vel_cross_node velKernel 30 14 20001 0xee6c7612e81695f3

vel_cross_node velKernel 30 15 20001 0x99b48bf7d91e8874

end NavierStokes.Nonuniqueness.Shifted.Upper
