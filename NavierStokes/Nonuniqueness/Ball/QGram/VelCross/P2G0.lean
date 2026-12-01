/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP2
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP2

/-!
# The cross kernel against the frozen velocities at nodes `0` to `15` of panel `2`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 2 0 20001 0x5c056db22fe82f6d

vel_cross_node residualKernel 2 1 20001 0x79b8b485e7909386

vel_cross_node residualKernel 2 2 20001 0x21d008dd30b54eb4

vel_cross_node residualKernel 2 3 20001 0x4af8b24e3e2934e8

vel_cross_node residualKernel 2 4 20001 0x3659addf493d66af

vel_cross_node residualKernel 2 5 20001 0x8125126203b6468d

vel_cross_node residualKernel 2 6 20001 0xf21f11d6d8931ffc

vel_cross_node residualKernel 2 7 20001 0xaa993f3a60247f57

vel_cross_node residualKernel 2 8 20001 0x880cfe181b16987f

vel_cross_node residualKernel 2 9 20001 0x3e26c4dde82fad80

vel_cross_node residualKernel 2 10 20001 0x254711e24633b0cb

vel_cross_node residualKernel 2 11 20001 0x24c599f1c569a947

vel_cross_node residualKernel 2 12 20001 0xb01884506f91fe44

vel_cross_node residualKernel 2 13 20001 0x0f772fd762dac105

vel_cross_node residualKernel 2 14 20001 0x0a40f66483c0ed2f

vel_cross_node residualKernel 2 15 20001 0x284f8915d363c1f3

end NavierStokes.Nonuniqueness.Ball
