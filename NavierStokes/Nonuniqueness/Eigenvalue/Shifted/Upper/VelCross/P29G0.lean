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
# The cross kernel against the upper family's frozen velocities at nodes `0` to `7` of panel `29`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 29 0 20001 0x6dfbaa85f565768d

vel_cross_node velKernel 29 1 20001 0xfdcb857d16d72d1b

vel_cross_node velKernel 29 2 20001 0x38326148e13441a4

vel_cross_node velKernel 29 3 20001 0x46fafe075a8f9a0e

vel_cross_node velKernel 29 4 20001 0x968a1db5bd913c84

vel_cross_node velKernel 29 5 20001 0x13f166fec19f66d3

vel_cross_node velKernel 29 6 20001 0x134f5ca0a6e4d91a

vel_cross_node velKernel 29 7 20001 0x46f5badc46ea17f3

end NavierStokes.Nonuniqueness.Shifted.Upper
