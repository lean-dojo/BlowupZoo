/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP0
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `16` to `23` of panel `0`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 0 16 20001 0xda04ba93e50cd747

vel_cross_node velKernel 0 17 20001 0x422216ed732c2903

vel_cross_node velKernel 0 18 20001 0xf9915d0732b05800

vel_cross_node velKernel 0 19 20001 0x89bdc6f3f738b8e7

vel_cross_node velKernel 0 20 20001 0x695370a7a6852316

vel_cross_node velKernel 0 21 20001 0x5a67fd1d98f2eaf8

vel_cross_node velKernel 0 22 20001 0x7616a58dc97799d3

vel_cross_node velKernel 0 23 20001 0xa2d8752deab8cf1e

end NavierStokes.Nonuniqueness.Shifted.Lower
