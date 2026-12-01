/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP11
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP11
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `16` to `31` of panel `11`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 11 16 20001 0xe77ba39d2c1d5d13

vel_cross_node velKernel 11 17 20001 0xd396861402af6f2e

vel_cross_node velKernel 11 18 20001 0x85051dfd53b51f57

vel_cross_node velKernel 11 19 20001 0xe2b22c39b3b177e8

vel_cross_node velKernel 11 20 20001 0x9dbdb18f7705ef0b

vel_cross_node velKernel 11 21 20001 0xc43ba0f0bb76dabe

vel_cross_node velKernel 11 22 20001 0x9151d5cfcce72dea

vel_cross_node velKernel 11 23 20001 0x001b044934128f4d

vel_cross_node velKernel 11 24 20001 0x0c0fffa74aef4158

vel_cross_node velKernel 11 25 20001 0xe1b40a12a5b5d246

vel_cross_node velKernel 11 26 20001 0x8650aa30c6495663

vel_cross_node velKernel 11 27 20001 0x1a714997f9dd8af6

vel_cross_node velKernel 11 28 20001 0x31518ec138c53504

vel_cross_node velKernel 11 29 20001 0x1c22de31a3899deb

vel_cross_node velKernel 11 30 20001 0x6f7cfbdbc7282248

vel_cross_node velKernel 11 31 20001 0x4ff8ac8b786449a7

end NavierStokes.Nonuniqueness.Shifted.Lower
