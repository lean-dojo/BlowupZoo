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
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `24` to `31` of panel `13`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 13 24 20001 0xe6fded8b02cf982f

vel_cross_node velKernel 13 25 20001 0x934e70fd0164c76a

vel_cross_node velKernel 13 26 20001 0x8a2c32f9a4bc9534

vel_cross_node velKernel 13 27 20001 0x3fc973f2e2c11b75

vel_cross_node velKernel 13 28 20001 0x2e2f1754374335d8

vel_cross_node velKernel 13 29 20001 0x5ca90db5ba05a0eb

vel_cross_node velKernel 13 30 20001 0x5868c0c2ed8995d2

vel_cross_node velKernel 13 31 20001 0x14fa0d49ed2a1b7f

end NavierStokes.Nonuniqueness.Shifted.Lower
