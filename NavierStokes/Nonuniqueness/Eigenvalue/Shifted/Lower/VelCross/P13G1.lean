/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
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
# The cross kernel against the lower family's frozen velocities at nodes `16` to `31` of panel `13`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 13 16 20001 0x2584d84f25e94882

vel_cross_node velKernel 13 17 20001 0x39bc374061c23c64

vel_cross_node velKernel 13 18 20001 0x57ba8a8b2db383dd

vel_cross_node velKernel 13 19 20001 0x26d5688fc232053e

vel_cross_node velKernel 13 20 20001 0x8c73dea1110729f3

vel_cross_node velKernel 13 21 20001 0xf4f397535cb73810

vel_cross_node velKernel 13 22 20001 0x8f7eddbfdc50cc4e

vel_cross_node velKernel 13 23 20001 0xb93478b692d07c3b

vel_cross_node velKernel 13 24 20001 0xe6fded8b02cf982f

vel_cross_node velKernel 13 25 20001 0x934e70fd0164c76a

vel_cross_node velKernel 13 26 20001 0x8a2c32f9a4bc9534

vel_cross_node velKernel 13 27 20001 0x3fc973f2e2c11b75

vel_cross_node velKernel 13 28 20001 0x2e2f1754374335d8

vel_cross_node velKernel 13 29 20001 0x5ca90db5ba05a0eb

vel_cross_node velKernel 13 30 20001 0x5868c0c2ed8995d2

vel_cross_node velKernel 13 31 20001 0x14fa0d49ed2a1b7f

end NavierStokes.Nonuniqueness.Shifted.Lower
