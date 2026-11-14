/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP26
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP26
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `24` to `31` of panel `26`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 26 24 20001 0x525a6532916f75ea

vel_cross_node velKernel 26 25 20001 0xed492449b11454d9

vel_cross_node velKernel 26 26 20001 0x62b8a99e4e625130

vel_cross_node velKernel 26 27 20001 0xb50f73f7f3c82afb

vel_cross_node velKernel 26 28 20001 0x27606541b680962b

vel_cross_node velKernel 26 29 20001 0xced1b4eafa1f6f68

vel_cross_node velKernel 26 30 20001 0xac3ff9e9e1a167d9

vel_cross_node velKernel 26 31 20001 0x63591b1105eb20fe

end NavierStokes.Nonuniqueness.Shifted.Lower
