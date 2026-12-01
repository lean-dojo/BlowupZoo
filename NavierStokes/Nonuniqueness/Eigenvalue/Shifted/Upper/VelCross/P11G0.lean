/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP11
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP11
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `0` to `15` of panel `11`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 11 0 20001 0x4bada6170dd20218

vel_cross_node velKernel 11 1 20001 0x6d83a341a38e24dd

vel_cross_node velKernel 11 2 20001 0xb23b25dbb653f5a6

vel_cross_node velKernel 11 3 20001 0x753138c2b7c1487a

vel_cross_node velKernel 11 4 20001 0x3ffa76bd6e5825b8

vel_cross_node velKernel 11 5 20001 0x377f2b513b4300c2

vel_cross_node velKernel 11 6 20001 0xfceeaff5fe6e9494

vel_cross_node velKernel 11 7 20001 0x8e3773d532e97efa

vel_cross_node velKernel 11 8 20001 0x78fcb3bafbf8f4c2

vel_cross_node velKernel 11 9 20001 0xea811a85f7de7393

vel_cross_node velKernel 11 10 20001 0x85ecdaff9be3d282

vel_cross_node velKernel 11 11 20001 0x1d63dab83a4a8fe1

vel_cross_node velKernel 11 12 20001 0x27e3113999460491

vel_cross_node velKernel 11 13 20001 0x13277b9b7a493b25

vel_cross_node velKernel 11 14 20001 0xca9216c39235e236

vel_cross_node velKernel 11 15 20001 0x1f2cbf90cdabb763

end NavierStokes.Nonuniqueness.Shifted.Upper
