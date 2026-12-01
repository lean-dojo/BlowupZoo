/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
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
# The cross kernel against the lower family's frozen velocities at nodes `16` to `31` of panel `0`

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

vel_cross_node velKernel 0 24 20001 0xc329eb6743914328

vel_cross_node velKernel 0 25 20001 0x718ca9f76fafb2e3

vel_cross_node velKernel 0 26 20001 0xd035c696581eeac0

vel_cross_node velKernel 0 27 20001 0x902d1c740833b9f0

vel_cross_node velKernel 0 28 20001 0x50b23f8d80f9444f

vel_cross_node velKernel 0 29 20001 0x1620a9b5c339ca58

vel_cross_node velKernel 0 30 20001 0x09a52d2aa211347b

vel_cross_node velKernel 0 31 20001 0x90de08d376b4adcb

end NavierStokes.Nonuniqueness.Shifted.Lower
