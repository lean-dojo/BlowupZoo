/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP20
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP20
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `0` to `7` of panel `20`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 20 0 20001 0xd61e758d4530010c

vel_cross_node velKernel 20 1 20001 0x3955aa04accf0cb1

vel_cross_node velKernel 20 2 20001 0x577bf81de45976a1

vel_cross_node velKernel 20 3 20001 0x3986edc4afe849d8

vel_cross_node velKernel 20 4 20001 0x07adec9b28d5d523

vel_cross_node velKernel 20 5 20001 0x8ea0dda9318282eb

vel_cross_node velKernel 20 6 20001 0x4b03815d96c37ff9

vel_cross_node velKernel 20 7 20001 0xf17500db4f5b4077

end NavierStokes.Nonuniqueness.Shifted.Upper
