/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP13
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP13
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `24` to `31` of panel `13`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 13 24 20001 0x67df3d50d1519177

vel_cross_node velKernel 13 25 20001 0x301cf15fc1573205

vel_cross_node velKernel 13 26 20001 0x430518625d832051

vel_cross_node velKernel 13 27 20001 0xcda6cfd025cd8c15

vel_cross_node velKernel 13 28 20001 0xabcad7092a8e3da7

vel_cross_node velKernel 13 29 20001 0x635553f7d7d60023

vel_cross_node velKernel 13 30 20001 0x6a3b24ae69c2ab95

vel_cross_node velKernel 13 31 20001 0x32f0835b55cfb244

end NavierStokes.Nonuniqueness.Shifted.Upper
