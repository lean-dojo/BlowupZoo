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
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `8` to `15` of panel `35`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 35 8 20001 0x54af04c639834627

vel_cross_node velKernel 35 9 20001 0x31841ee5fa99b917

vel_cross_node velKernel 35 10 20001 0xc884525ed9bd4b3d

vel_cross_node velKernel 35 11 20001 0xf2d5140196e005c3

vel_cross_node velKernel 35 12 20001 0x48754a264faad1b2

vel_cross_node velKernel 35 13 20001 0xfd9d89f5b0302b27

vel_cross_node velKernel 35 14 20001 0x016b6d3a21b9efaa

vel_cross_node velKernel 35 15 20001 0xaab1ea6133d0a074

end NavierStokes.Nonuniqueness.Shifted.Upper
