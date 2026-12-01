/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP17
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP17
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `16` to `31` of panel `17`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 17 16 20001 0x6d88fc8ed1f239eb

vel_cross_node velKernel 17 17 20001 0x57c7c0662b40095a

vel_cross_node velKernel 17 18 20001 0xfdb77be7f88018c5

vel_cross_node velKernel 17 19 20001 0x214a8bfcfe55b6ae

vel_cross_node velKernel 17 20 20001 0xbbf19fcd08c86c8c

vel_cross_node velKernel 17 21 20001 0x9ee20d254c9021e7

vel_cross_node velKernel 17 22 20001 0x76e0ed300a36506f

vel_cross_node velKernel 17 23 20001 0x7853406a662bb1e6

vel_cross_node velKernel 17 24 20001 0xba4b03ccfbb6cb15

vel_cross_node velKernel 17 25 20001 0x94c52fa686a9eba8

vel_cross_node velKernel 17 26 20001 0x1f7ada540add7ed3

vel_cross_node velKernel 17 27 20001 0xbcc87cd63b0b8da0

vel_cross_node velKernel 17 28 20001 0x104ba66da61b745b

vel_cross_node velKernel 17 29 20001 0x2e3615978296af76

vel_cross_node velKernel 17 30 20001 0x635311ab791d257b

vel_cross_node velKernel 17 31 20001 0xf5e37221aea14de9

end NavierStokes.Nonuniqueness.Shifted.Lower
