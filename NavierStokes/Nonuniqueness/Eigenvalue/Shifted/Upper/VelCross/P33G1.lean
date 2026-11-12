/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP33
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP33
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `8` to `15` of panel `33`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 33 8 20001 0x7373f0a15883999b

vel_cross_node velKernel 33 9 20001 0x7632ffa0c9f024b0

vel_cross_node velKernel 33 10 20001 0xbf47967f7c0e5308

vel_cross_node velKernel 33 11 20001 0x169266d8aad87cb9

vel_cross_node velKernel 33 12 20001 0x2438c622d66c55cf

vel_cross_node velKernel 33 13 20001 0x8b1becb867f8f345

vel_cross_node velKernel 33 14 20001 0xc72f33194721e63a

vel_cross_node velKernel 33 15 20001 0xbe55b777de464a95

end NavierStokes.Nonuniqueness.Shifted.Upper
