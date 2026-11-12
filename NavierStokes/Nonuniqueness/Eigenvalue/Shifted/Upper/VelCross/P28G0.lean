/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP28
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP28
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `0` to `7` of panel `28`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 28 0 20001 0xea2cfe0f2ea3774e

vel_cross_node velKernel 28 1 20001 0x46202e1bce12c2ca

vel_cross_node velKernel 28 2 20001 0x5a832900c4fc2bb6

vel_cross_node velKernel 28 3 20001 0x3f14d1c8fa50f45c

vel_cross_node velKernel 28 4 20001 0x93b71268dd235488

vel_cross_node velKernel 28 5 20001 0x157528abdb8bb68a

vel_cross_node velKernel 28 6 20001 0x705b8cc0b0463131

vel_cross_node velKernel 28 7 20001 0xecd904034888ceff

end NavierStokes.Nonuniqueness.Shifted.Upper
