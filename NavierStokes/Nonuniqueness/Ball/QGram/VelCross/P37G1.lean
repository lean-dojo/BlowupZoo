/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP37
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP37

/-!
# The cross kernel against the frozen velocities at nodes `16` to `31` of panel `37`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 37 16 20001 0x8741c5988d8ba8f8

vel_cross_node residualKernel 37 17 20001 0x55f533a3adf50f9f

vel_cross_node residualKernel 37 18 20001 0x817d83bdb7a37359

vel_cross_node residualKernel 37 19 20001 0xcae031617a9c3578

vel_cross_node residualKernel 37 20 20001 0x864e0fc61de38bbe

vel_cross_node residualKernel 37 21 20001 0x3a4b2c1deba96a78

vel_cross_node residualKernel 37 22 20001 0x1236d8d57120efee

vel_cross_node residualKernel 37 23 20001 0x4071971459d24aab

vel_cross_node residualKernel 37 24 20001 0xb4426f6eae492e45

vel_cross_node residualKernel 37 25 20001 0x8c3ec99870513c00

vel_cross_node residualKernel 37 26 20001 0x0630637227bf14b5

vel_cross_node residualKernel 37 27 20001 0x01321a6026506ac3

vel_cross_node residualKernel 37 28 20001 0xd624997b2fb9ab08

vel_cross_node residualKernel 37 29 20001 0x9bfca7047c57cc1a

vel_cross_node residualKernel 37 30 20001 0x7e447bf90ccec242

vel_cross_node residualKernel 37 31 20001 0x7b5d4561181db4ab

end NavierStokes.Nonuniqueness.Ball
