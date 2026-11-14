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
# The cross kernel against the upper family's frozen velocities at nodes `0` to `7` of panel `34`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 34 0 20001 0x4bd76eafec40d27b

vel_cross_node velKernel 34 1 20001 0x15575ec9a822e382

vel_cross_node velKernel 34 2 20001 0xad3d080f36876084

vel_cross_node velKernel 34 3 20001 0x0cd000c779ce3049

vel_cross_node velKernel 34 4 20001 0xecd9bef1c665d145

vel_cross_node velKernel 34 5 20001 0x72b74db84761f619

vel_cross_node velKernel 34 6 20001 0xd021c1fec1872d55

vel_cross_node velKernel 34 7 20001 0xa857e50ef60bda34

end NavierStokes.Nonuniqueness.Shifted.Upper
