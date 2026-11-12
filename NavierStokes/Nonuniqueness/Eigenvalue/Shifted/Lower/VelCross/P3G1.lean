/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP3
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP3
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `8` to `15` of panel `3`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 3 8 20001 0x6f1954afe6067ec7

vel_cross_node velKernel 3 9 20001 0xbb0de1f55be34d67

vel_cross_node velKernel 3 10 20001 0x0aba32bdf1af2d4e

vel_cross_node velKernel 3 11 20001 0xd48d551ffb89ea33

vel_cross_node velKernel 3 12 20001 0xdc97e15ed4d1b656

vel_cross_node velKernel 3 13 20001 0x195f2207d74a2234

vel_cross_node velKernel 3 14 20001 0x9af05e826b8838c1

vel_cross_node velKernel 3 15 20001 0x9591dc0b5e7d3cd2

end NavierStokes.Nonuniqueness.Shifted.Lower
