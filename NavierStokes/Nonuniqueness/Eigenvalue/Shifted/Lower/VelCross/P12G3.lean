/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP12
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP12
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `24` to `31` of panel `12`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 12 24 20001 0x099427b0ebc227d8

vel_cross_node velKernel 12 25 20001 0x61cf321b871eb939

vel_cross_node velKernel 12 26 20001 0x3b4887e4a1c931a6

vel_cross_node velKernel 12 27 20001 0x8e2946a7b77b99a3

vel_cross_node velKernel 12 28 20001 0x4d70045b4bd9f852

vel_cross_node velKernel 12 29 20001 0x3ced08e7e4117fea

vel_cross_node velKernel 12 30 20001 0xf1774364ad9d99f4

vel_cross_node velKernel 12 31 20001 0xb9b7be5e8ad9813b

end NavierStokes.Nonuniqueness.Shifted.Lower
