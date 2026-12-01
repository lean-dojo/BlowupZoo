/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP25
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP25
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `16` to `31` of panel `25`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 25 16 20001 0xfeac228446cbe3d1

vel_cross_node velKernel 25 17 20001 0x0facceb670da8a95

vel_cross_node velKernel 25 18 20001 0xa7d75b617a378007

vel_cross_node velKernel 25 19 20001 0x2d64f157502b939a

vel_cross_node velKernel 25 20 20001 0x51edcfc93c689b85

vel_cross_node velKernel 25 21 20001 0xbadb4ab66aeee9df

vel_cross_node velKernel 25 22 20001 0x3e7483255139abac

vel_cross_node velKernel 25 23 20001 0x246623b240bab100

vel_cross_node velKernel 25 24 20001 0xd021c371d590480e

vel_cross_node velKernel 25 25 20001 0x264f68661a11153e

vel_cross_node velKernel 25 26 20001 0x3565c47f583d6ee9

vel_cross_node velKernel 25 27 20001 0xacc62de5aa624983

vel_cross_node velKernel 25 28 20001 0x151281b590265b84

vel_cross_node velKernel 25 29 20001 0x5494dcaa78fc27c6

vel_cross_node velKernel 25 30 20001 0x034acab1629ee614

vel_cross_node velKernel 25 31 20001 0xc2e887c72ea640fc

end NavierStokes.Nonuniqueness.Shifted.Upper
