/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP21
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP21
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `8` to `15` of panel `21`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 21 8 20001 0xea80232918339b31

vel_cross_node velKernel 21 9 20001 0x23940180c037437d

vel_cross_node velKernel 21 10 20001 0xfd41348029cabb86

vel_cross_node velKernel 21 11 20001 0xfdf7368306690f3c

vel_cross_node velKernel 21 12 20001 0x907b7d84b493b04d

vel_cross_node velKernel 21 13 20001 0xe646fefd7872db41

vel_cross_node velKernel 21 14 20001 0x7b380c719c45031c

vel_cross_node velKernel 21 15 20001 0x072999c093720abe

end NavierStokes.Nonuniqueness.Shifted.Upper
