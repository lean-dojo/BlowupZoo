/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP19
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP19
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `24` to `31` of panel `19`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 19 24 20001 0xe9e536c775dba43f

vel_cross_node velKernel 19 25 20001 0x589d3e8da5465eac

vel_cross_node velKernel 19 26 20001 0x5c183010ddf6a36c

vel_cross_node velKernel 19 27 20001 0xe71f7b6fb7b3b2f5

vel_cross_node velKernel 19 28 20001 0xe6b8d931b0a77057

vel_cross_node velKernel 19 29 20001 0xf8cb428262d9ddf3

vel_cross_node velKernel 19 30 20001 0xe6adebba9ae5b717

vel_cross_node velKernel 19 31 20001 0x47c3e8df00d7cc4a

end NavierStokes.Nonuniqueness.Shifted.Lower
