/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP30
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP30
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `16` to `31` of panel `30`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 30 16 20001 0x3afa498d4cd9dfa0

vel_cross_node velKernel 30 17 20001 0x1de0cdfdbae915e6

vel_cross_node velKernel 30 18 20001 0x5cda1a7b43c300d9

vel_cross_node velKernel 30 19 20001 0x670bd909ec721c70

vel_cross_node velKernel 30 20 20001 0x90fa24978908b0e7

vel_cross_node velKernel 30 21 20001 0x05c6291bcbe7055c

vel_cross_node velKernel 30 22 20001 0xdfaf8d307b0934b9

vel_cross_node velKernel 30 23 20001 0x4ad2c1739f2fb9f1

vel_cross_node velKernel 30 24 20001 0x9f8eaf20b707cb9e

vel_cross_node velKernel 30 25 20001 0x65dbb0804466cae5

vel_cross_node velKernel 30 26 20001 0xcb816e9f62044cb8

vel_cross_node velKernel 30 27 20001 0x105938133145c437

vel_cross_node velKernel 30 28 20001 0x726dfb40b4ec0e0e

vel_cross_node velKernel 30 29 20001 0x2529fe4560296f14

vel_cross_node velKernel 30 30 20001 0x53ec1d8d6493c89e

vel_cross_node velKernel 30 31 20001 0x4f3c7e0c82e32985

end NavierStokes.Nonuniqueness.Shifted.Lower
