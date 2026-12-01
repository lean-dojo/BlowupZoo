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

/-!
# The cross kernel against the frozen velocities at nodes `0` to `15` of panel `11`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 11 0 20001 0x691ce13c3df82d6c

vel_cross_node residualKernel 11 1 20001 0xa88f83309626dde7

vel_cross_node residualKernel 11 2 20001 0xc2f527b4306ed671

vel_cross_node residualKernel 11 3 20001 0x9eecaac5f4bb54f6

vel_cross_node residualKernel 11 4 20001 0xef6421c194845d1e

vel_cross_node residualKernel 11 5 20001 0xb5e644f530a2889c

vel_cross_node residualKernel 11 6 20001 0xb01788fc9b510a03

vel_cross_node residualKernel 11 7 20001 0x38c0a5f0f3f911e9

vel_cross_node residualKernel 11 8 20001 0x84af4ac96e60984a

vel_cross_node residualKernel 11 9 20001 0x40b9900d9b8fa342

vel_cross_node residualKernel 11 10 20001 0x1b18d581ed4ddff6

vel_cross_node residualKernel 11 11 20001 0xbffed3f35c7dca44

vel_cross_node residualKernel 11 12 20001 0x91a3f98e2bbc212e

vel_cross_node residualKernel 11 13 20001 0x7cbe52d5ce49b51f

vel_cross_node residualKernel 11 14 20001 0x9aa42be851b9b883

vel_cross_node residualKernel 11 15 20001 0xf737430e28a90039

end NavierStokes.Nonuniqueness.Ball
