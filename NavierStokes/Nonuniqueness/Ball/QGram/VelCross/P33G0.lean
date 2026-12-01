/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP33
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP33

/-!
# The cross kernel against the frozen velocities at nodes `0` to `15` of panel `33`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 33 0 20001 0x66920a4b363216aa

vel_cross_node residualKernel 33 1 20001 0x6ee739c20c027132

vel_cross_node residualKernel 33 2 20001 0x97b65db316b1739d

vel_cross_node residualKernel 33 3 20001 0x3cf480ce4f537f5d

vel_cross_node residualKernel 33 4 20001 0x342286a09adb7c93

vel_cross_node residualKernel 33 5 20001 0xc576825be0514b12

vel_cross_node residualKernel 33 6 20001 0x982bde72f335f45a

vel_cross_node residualKernel 33 7 20001 0x09b66a21e3e59fae

vel_cross_node residualKernel 33 8 20001 0x1a109656c495b4f6

vel_cross_node residualKernel 33 9 20001 0x79878f82659e5365

vel_cross_node residualKernel 33 10 20001 0x2dbd2e907e9587d3

vel_cross_node residualKernel 33 11 20001 0x3ac7ca79e83d7a0a

vel_cross_node residualKernel 33 12 20001 0x8c13096558495783

vel_cross_node residualKernel 33 13 20001 0xae29bba40468c29e

vel_cross_node residualKernel 33 14 20001 0xae711069ffcba2a9

vel_cross_node residualKernel 33 15 20001 0x05c751f76da65590

end NavierStokes.Nonuniqueness.Ball
