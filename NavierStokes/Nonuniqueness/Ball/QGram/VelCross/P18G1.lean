/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP18
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP18

/-!
# The cross kernel against the frozen velocities at nodes `16` to `31` of panel `18`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 18 16 20001 0x1aee93db52a01b02

vel_cross_node residualKernel 18 17 20001 0x5a2832483821246e

vel_cross_node residualKernel 18 18 20001 0x7f24ee6d9626d1b0

vel_cross_node residualKernel 18 19 20001 0x6feeef8b346f8918

vel_cross_node residualKernel 18 20 20001 0x313a3b47d1520d92

vel_cross_node residualKernel 18 21 20001 0x86a29726a9d455a7

vel_cross_node residualKernel 18 22 20001 0x47d6541487a2cc58

vel_cross_node residualKernel 18 23 20001 0x10b833fa3e735f4e

vel_cross_node residualKernel 18 24 20001 0x02ff25f6b8eea0e5

vel_cross_node residualKernel 18 25 20001 0xe7497171dda24f65

vel_cross_node residualKernel 18 26 20001 0x6907679c84956782

vel_cross_node residualKernel 18 27 20001 0x428c01f6de391522

vel_cross_node residualKernel 18 28 20001 0x653a9e50d875e3a2

vel_cross_node residualKernel 18 29 20001 0x4257a903c0fc4008

vel_cross_node residualKernel 18 30 20001 0xb9a175a3403c50e6

vel_cross_node residualKernel 18 31 20001 0xde517ca930b53c97

end NavierStokes.Nonuniqueness.Ball
