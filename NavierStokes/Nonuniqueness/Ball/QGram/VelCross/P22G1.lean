/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP22
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP22

/-!
# The cross kernel against the frozen velocities at nodes `16` to `31` of panel `22`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 22 16 20001 0xb8f5d1a44b9dbca6

vel_cross_node residualKernel 22 17 20001 0xd6f9c1df9631ac53

vel_cross_node residualKernel 22 18 20001 0x3ff0e7dfd88a5fe3

vel_cross_node residualKernel 22 19 20001 0xe25e3a4d82be7598

vel_cross_node residualKernel 22 20 20001 0x0ece4942cf030a0d

vel_cross_node residualKernel 22 21 20001 0xb258f97c77df5b57

vel_cross_node residualKernel 22 22 20001 0xeb325976270974ba

vel_cross_node residualKernel 22 23 20001 0xf5d859425751f610

vel_cross_node residualKernel 22 24 20001 0x912b85e39ff4d44c

vel_cross_node residualKernel 22 25 20001 0x428ffd54214415a9

vel_cross_node residualKernel 22 26 20001 0xca7a6cde59ef27e1

vel_cross_node residualKernel 22 27 20001 0xcfcd6f0a4f293938

vel_cross_node residualKernel 22 28 20001 0x7793f2d5989e4a0b

vel_cross_node residualKernel 22 29 20001 0x6332847f60cae2e7

vel_cross_node residualKernel 22 30 20001 0x78f97ce86a7c46a0

vel_cross_node residualKernel 22 31 20001 0x6fe200b776312f3e

end NavierStokes.Nonuniqueness.Ball
