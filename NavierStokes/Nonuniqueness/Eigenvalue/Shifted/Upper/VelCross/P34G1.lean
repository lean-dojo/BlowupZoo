/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP34
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP34
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `8` to `15` of panel `34`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 34 8 20001 0x8200e1397bf540bc

vel_cross_node velKernel 34 9 20001 0x9c671b49f4baff58

vel_cross_node velKernel 34 10 20001 0xa90a68f1fd7c334e

vel_cross_node velKernel 34 11 20001 0x46a3ff2f51f2ab6f

vel_cross_node velKernel 34 12 20001 0x168078a864a76c3d

vel_cross_node velKernel 34 13 20001 0x8c0aefccf0ff59ab

vel_cross_node velKernel 34 14 20001 0x9a6561e61fe4d2e2

vel_cross_node velKernel 34 15 20001 0x60a45dee1961eaf4

end NavierStokes.Nonuniqueness.Shifted.Upper
