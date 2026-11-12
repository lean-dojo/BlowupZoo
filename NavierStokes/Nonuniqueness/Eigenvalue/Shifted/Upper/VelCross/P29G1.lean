/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP29
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP29
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `8` to `15` of panel `29`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 29 8 20001 0xe1b9658f7eb1a17a

vel_cross_node velKernel 29 9 20001 0x7db0a4c91a02adee

vel_cross_node velKernel 29 10 20001 0x8f4dd1661b7c3fcf

vel_cross_node velKernel 29 11 20001 0x6e5a0d5cbd1f394c

vel_cross_node velKernel 29 12 20001 0x735666bcdaf060b6

vel_cross_node velKernel 29 13 20001 0xc949451cdab67508

vel_cross_node velKernel 29 14 20001 0xc4259f009126e460

vel_cross_node velKernel 29 15 20001 0x27edf32d692224cb

end NavierStokes.Nonuniqueness.Shifted.Upper
