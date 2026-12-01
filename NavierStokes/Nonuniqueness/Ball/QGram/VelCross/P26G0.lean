/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP26
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP26

/-!
# The cross kernel against the frozen velocities at nodes `0` to `15` of panel `26`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 26 0 20001 0xf970985ec5624d01

vel_cross_node residualKernel 26 1 20001 0xde5bba3605f25db0

vel_cross_node residualKernel 26 2 20001 0xb4f7432752f74f9f

vel_cross_node residualKernel 26 3 20001 0x38e4028df2dbf710

vel_cross_node residualKernel 26 4 20001 0x85217cad538b860d

vel_cross_node residualKernel 26 5 20001 0x6e3412569dfb0cd5

vel_cross_node residualKernel 26 6 20001 0xbcfee8271036c163

vel_cross_node residualKernel 26 7 20001 0x0b48e068dba89c84

vel_cross_node residualKernel 26 8 20001 0x0f40fa0bab9ec3a1

vel_cross_node residualKernel 26 9 20001 0x59e2215dc93c9e89

vel_cross_node residualKernel 26 10 20001 0xc9667b2a71dea7a2

vel_cross_node residualKernel 26 11 20001 0x84c007a22350fe3e

vel_cross_node residualKernel 26 12 20001 0xaa77ee80533a2b82

vel_cross_node residualKernel 26 13 20001 0x7fd377aed4388ad4

vel_cross_node residualKernel 26 14 20001 0xf6c3dd0a81e09660

vel_cross_node residualKernel 26 15 20001 0x2f63c545855573d9

end NavierStokes.Nonuniqueness.Ball
