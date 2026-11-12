/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP16
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP16

/-!
# The cross kernel against the frozen velocities at nodes `24` to `31` of panel `16`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 16 24 20001 0xf4b057138288d884

vel_cross_node residualKernel 16 25 20001 0x2d19e1cd23fb4479

vel_cross_node residualKernel 16 26 20001 0x52155fae08627fa6

vel_cross_node residualKernel 16 27 20001 0xbb650b1d4392f1f0

vel_cross_node residualKernel 16 28 20001 0xcbf1a1eeb1a2f6f8

vel_cross_node residualKernel 16 29 20001 0x7de926876229eee6

vel_cross_node residualKernel 16 30 20001 0xd54890a7a4743552

vel_cross_node residualKernel 16 31 20001 0xbae088228316dd19

end NavierStokes.Nonuniqueness.Ball
