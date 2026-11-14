/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP21
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP21
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `24` to `31` of panel `21`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 21 24 20001 0xa1b352d8aeaa28b4

vel_cross_node velKernel 21 25 20001 0xc2038e5d4927b6f6

vel_cross_node velKernel 21 26 20001 0x8d3c5578ac43c6f5

vel_cross_node velKernel 21 27 20001 0x8836e63329a31189

vel_cross_node velKernel 21 28 20001 0x199ec8b8889bbc64

vel_cross_node velKernel 21 29 20001 0x61e05916e831033f

vel_cross_node velKernel 21 30 20001 0x126fd66c46c089f0

vel_cross_node velKernel 21 31 20001 0x2158c7438e59f5bc

end NavierStokes.Nonuniqueness.Shifted.Lower
