/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP13
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP13
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `16` to `23` of panel `13`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 13 16 20001 0x29c8bc145dbcebdc

vel_cross_node velKernel 13 17 20001 0x23f30ccd19095bdc

vel_cross_node velKernel 13 18 20001 0xeacdf791e29274f8

vel_cross_node velKernel 13 19 20001 0xe97b829d322949e3

vel_cross_node velKernel 13 20 20001 0xbe2b2a4e4e9563ea

vel_cross_node velKernel 13 21 20001 0x396d038b7c3047b4

vel_cross_node velKernel 13 22 20001 0x3a325c6ddc633464

vel_cross_node velKernel 13 23 20001 0x70b14d7cc8cd6b36

end NavierStokes.Nonuniqueness.Shifted.Upper
