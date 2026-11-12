/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP10
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP10
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `0` to `7` of panel `10`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 10 0 20001 0xb315ca5fc55c5269

vel_cross_node velKernel 10 1 20001 0x6a7078abbf7952ed

vel_cross_node velKernel 10 2 20001 0x7675b9260b2ca44a

vel_cross_node velKernel 10 3 20001 0xbd511cd45c8779c8

vel_cross_node velKernel 10 4 20001 0xc6dc23a59108235e

vel_cross_node velKernel 10 5 20001 0x0eb29e3e189c7d9b

vel_cross_node velKernel 10 6 20001 0x404043ea9f78aebd

vel_cross_node velKernel 10 7 20001 0xeff05af0c256f6d3

end NavierStokes.Nonuniqueness.Shifted.Lower
