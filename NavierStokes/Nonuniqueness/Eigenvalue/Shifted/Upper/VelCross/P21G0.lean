/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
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
# The cross kernel against the upper family's frozen velocities at nodes `0` to `15` of panel `21`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 21 0 20001 0x46682bfb8a38eb3b

vel_cross_node velKernel 21 1 20001 0x85db4f5d749c898d

vel_cross_node velKernel 21 2 20001 0x4da37ce96510f1ca

vel_cross_node velKernel 21 3 20001 0x8d461ee0b642d17a

vel_cross_node velKernel 21 4 20001 0xb57bc8f3ce9d8162

vel_cross_node velKernel 21 5 20001 0x818b675dfb794dc0

vel_cross_node velKernel 21 6 20001 0x580b0a9526f7ed86

vel_cross_node velKernel 21 7 20001 0x7c136c4c8d421fc7

vel_cross_node velKernel 21 8 20001 0xea80232918339b31

vel_cross_node velKernel 21 9 20001 0x23940180c037437d

vel_cross_node velKernel 21 10 20001 0xfd41348029cabb86

vel_cross_node velKernel 21 11 20001 0xfdf7368306690f3c

vel_cross_node velKernel 21 12 20001 0x907b7d84b493b04d

vel_cross_node velKernel 21 13 20001 0xe646fefd7872db41

vel_cross_node velKernel 21 14 20001 0x7b380c719c45031c

vel_cross_node velKernel 21 15 20001 0x072999c093720abe

end NavierStokes.Nonuniqueness.Shifted.Upper
