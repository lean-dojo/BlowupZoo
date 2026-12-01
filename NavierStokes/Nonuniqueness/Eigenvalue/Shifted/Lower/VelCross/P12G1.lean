/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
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
# The cross kernel against the lower family's frozen velocities at nodes `16` to `31` of panel `12`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 12 16 20001 0x74d8be4c141b11d6

vel_cross_node velKernel 12 17 20001 0x1ec9701bbec8edf0

vel_cross_node velKernel 12 18 20001 0x5e44c60a9f8b92eb

vel_cross_node velKernel 12 19 20001 0xf5950630db8ec9e5

vel_cross_node velKernel 12 20 20001 0xaf6e1ed227c870c6

vel_cross_node velKernel 12 21 20001 0x1affb7f0b3a9fb5b

vel_cross_node velKernel 12 22 20001 0x037f4796534942c3

vel_cross_node velKernel 12 23 20001 0x5d14391ec206c01e

vel_cross_node velKernel 12 24 20001 0x099427b0ebc227d8

vel_cross_node velKernel 12 25 20001 0x61cf321b871eb939

vel_cross_node velKernel 12 26 20001 0x3b4887e4a1c931a6

vel_cross_node velKernel 12 27 20001 0x8e2946a7b77b99a3

vel_cross_node velKernel 12 28 20001 0x4d70045b4bd9f852

vel_cross_node velKernel 12 29 20001 0x3ced08e7e4117fea

vel_cross_node velKernel 12 30 20001 0xf1774364ad9d99f4

vel_cross_node velKernel 12 31 20001 0xb9b7be5e8ad9813b

end NavierStokes.Nonuniqueness.Shifted.Lower
