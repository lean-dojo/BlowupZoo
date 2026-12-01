/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP23
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP23
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `16` to `31` of panel `23`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 23 16 20001 0x3a25953951ca027b

vel_cross_node velKernel 23 17 20001 0x173cee03756df49b

vel_cross_node velKernel 23 18 20001 0x3160ff59c9bf83e4

vel_cross_node velKernel 23 19 20001 0x8f66e7e0505d92fd

vel_cross_node velKernel 23 20 20001 0x0fb4144027b03b3b

vel_cross_node velKernel 23 21 20001 0x9cec39fc8ffca9b4

vel_cross_node velKernel 23 22 20001 0x8914da50248c09ce

vel_cross_node velKernel 23 23 20001 0x63a518030a3be831

vel_cross_node velKernel 23 24 20001 0x6fcd544bfa17262e

vel_cross_node velKernel 23 25 20001 0xda11d2a569d52fdd

vel_cross_node velKernel 23 26 20001 0x3e28f23917593a3b

vel_cross_node velKernel 23 27 20001 0xa9352de4af1dad95

vel_cross_node velKernel 23 28 20001 0x8b376ad9c0c66297

vel_cross_node velKernel 23 29 20001 0x87715006a36c63ad

vel_cross_node velKernel 23 30 20001 0xb52659529e1f2563

vel_cross_node velKernel 23 31 20001 0x91a97201056fefde

end NavierStokes.Nonuniqueness.Shifted.Upper
