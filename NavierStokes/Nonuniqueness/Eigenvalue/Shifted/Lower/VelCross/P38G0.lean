/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP38
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP38
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `0` to `7` of panel `38`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 38 0 20001 0x87895c7db486100e

vel_cross_node velKernel 38 1 20001 0x4ea9012a2ed6db5a

vel_cross_node velKernel 38 2 20001 0x5cd14bd94188b214

vel_cross_node velKernel 38 3 20001 0xbc33d399a51756bf

vel_cross_node velKernel 38 4 20001 0xd858771bf471b76d

vel_cross_node velKernel 38 5 20001 0xbeefe0d7a51154c5

vel_cross_node velKernel 38 6 20001 0xb86dc4d7c265dd07

vel_cross_node velKernel 38 7 20001 0xf50fd97b4ad52959

end NavierStokes.Nonuniqueness.Shifted.Lower
