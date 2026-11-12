/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP35
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP35
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `8` to `15` of panel `35`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 35 8 20001 0x5bac6b2b6fa37ce6

vel_cross_node velKernel 35 9 20001 0x681af6227090d753

vel_cross_node velKernel 35 10 20001 0xb17911f1f19e8fa6

vel_cross_node velKernel 35 11 20001 0x83286233944aeaaa

vel_cross_node velKernel 35 12 20001 0xa73d11d59b038d82

vel_cross_node velKernel 35 13 20001 0x159e50d2cc35da26

vel_cross_node velKernel 35 14 20001 0xa734a90743df278a

vel_cross_node velKernel 35 15 20001 0x9633f2902998bc14

end NavierStokes.Nonuniqueness.Shifted.Lower
