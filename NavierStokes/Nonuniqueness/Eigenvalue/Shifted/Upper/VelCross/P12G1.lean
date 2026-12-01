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
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `16` to `31` of panel `12`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 12 16 20001 0xdc31d90e6dec35c9

vel_cross_node velKernel 12 17 20001 0x72053f1896782281

vel_cross_node velKernel 12 18 20001 0x7086456ce11de59c

vel_cross_node velKernel 12 19 20001 0xa185027f5336797c

vel_cross_node velKernel 12 20 20001 0xd893db1878ffa4a9

vel_cross_node velKernel 12 21 20001 0xc7a96ffcf2d69734

vel_cross_node velKernel 12 22 20001 0xabe144020899ee29

vel_cross_node velKernel 12 23 20001 0xa4df130ddfd37ec9

vel_cross_node velKernel 12 24 20001 0x2b94efa2eb6f2cd5

vel_cross_node velKernel 12 25 20001 0x48979f824848e558

vel_cross_node velKernel 12 26 20001 0xe670b396788936c2

vel_cross_node velKernel 12 27 20001 0x42f1e83d73a8d87e

vel_cross_node velKernel 12 28 20001 0x8948864799556ba4

vel_cross_node velKernel 12 29 20001 0xa058026830073909

vel_cross_node velKernel 12 30 20001 0x217a7fe488f3aa8e

vel_cross_node velKernel 12 31 20001 0x18d787db720d7da8

end NavierStokes.Nonuniqueness.Shifted.Upper
