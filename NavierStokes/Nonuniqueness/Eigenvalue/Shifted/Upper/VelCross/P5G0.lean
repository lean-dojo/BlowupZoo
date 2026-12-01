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
# The cross kernel against the upper family's frozen velocities at nodes `0` to `15` of panel `5`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 5 0 20001 0xca20bf043e4391f1

vel_cross_node velKernel 5 1 20001 0x88a81b2848c58563

vel_cross_node velKernel 5 2 20001 0x95d2ced0e5b0b908

vel_cross_node velKernel 5 3 20001 0xd0bf6dc4ee317ca4

vel_cross_node velKernel 5 4 20001 0x100abf7720aabc8e

vel_cross_node velKernel 5 5 20001 0x392f4f84fbe7bf92

vel_cross_node velKernel 5 6 20001 0xf538f05fb477080b

vel_cross_node velKernel 5 7 20001 0xe4cd0d99853cbaa4

vel_cross_node velKernel 5 8 20001 0xb62bd3d25a086cef

vel_cross_node velKernel 5 9 20001 0x437c980fe1145a25

vel_cross_node velKernel 5 10 20001 0x71e93cb8d588f457

vel_cross_node velKernel 5 11 20001 0x096035f5ae58e06f

vel_cross_node velKernel 5 12 20001 0xafc4b3388a7ea1c8

vel_cross_node velKernel 5 13 20001 0x09e4608cada46c79

vel_cross_node velKernel 5 14 20001 0x9b970f97d323aebe

vel_cross_node velKernel 5 15 20001 0x1f045947ee101afa

end NavierStokes.Nonuniqueness.Shifted.Upper
