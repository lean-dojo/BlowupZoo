/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP4
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP4
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `16` to `23` of panel `4`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 4 16 20001 0x1ac0e26a279571d2

vel_cross_node velKernel 4 17 20001 0xa792de36895d1480

vel_cross_node velKernel 4 18 20001 0xfd57e50a82fcce31

vel_cross_node velKernel 4 19 20001 0xe3a0762f896d3202

vel_cross_node velKernel 4 20 20001 0x8ff994ba05d4775e

vel_cross_node velKernel 4 21 20001 0x12e5566764956ee5

vel_cross_node velKernel 4 22 20001 0x6c5fe68805e1b127

vel_cross_node velKernel 4 23 20001 0x59665a92babf332d

end NavierStokes.Nonuniqueness.Shifted.Lower
