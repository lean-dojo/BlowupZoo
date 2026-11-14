/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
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
# The cross kernel against the upper family's frozen velocities at nodes `16` to `23` of panel `23`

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

end NavierStokes.Nonuniqueness.Shifted.Upper
