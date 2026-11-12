/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP28
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP28
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `24` to `31` of panel `28`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 28 24 20001 0xa97a1bf08636181b

vel_cross_node velKernel 28 25 20001 0x10c97c68a4831bd1

vel_cross_node velKernel 28 26 20001 0x2f979f79b8d0918d

vel_cross_node velKernel 28 27 20001 0xea2a702a234f8e66

vel_cross_node velKernel 28 28 20001 0xfcae23b0626ebb41

vel_cross_node velKernel 28 29 20001 0x485210c0458bf780

vel_cross_node velKernel 28 30 20001 0xdb6e3f2b45bb4849

vel_cross_node velKernel 28 31 20001 0x6b63bd35ea9dee89

end NavierStokes.Nonuniqueness.Shifted.Lower
