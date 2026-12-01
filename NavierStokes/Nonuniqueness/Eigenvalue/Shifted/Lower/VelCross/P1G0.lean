/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP1
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `0` to `15` of panel `1`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 1 0 20001 0xe5274f23ed551e9e

vel_cross_node velKernel 1 1 20001 0x5756d8cb59625073

vel_cross_node velKernel 1 2 20001 0x8956414ab6fba8e7

vel_cross_node velKernel 1 3 20001 0x5f449df512ba9d6f

vel_cross_node velKernel 1 4 20001 0xe6aa748ba2b402ee

vel_cross_node velKernel 1 5 20001 0xba26e53060191d60

vel_cross_node velKernel 1 6 20001 0xce58b4222a0624eb

vel_cross_node velKernel 1 7 20001 0xc197cd3d1149c3dd

vel_cross_node velKernel 1 8 20001 0x3f21e218e2a7e343

vel_cross_node velKernel 1 9 20001 0xe387191c94dc5f0a

vel_cross_node velKernel 1 10 20001 0x85ad77c60e033596

vel_cross_node velKernel 1 11 20001 0xfad37c59ef00b4c5

vel_cross_node velKernel 1 12 20001 0x4a78c6a1e7fc3375

vel_cross_node velKernel 1 13 20001 0x6d3dcd57362c9d6d

vel_cross_node velKernel 1 14 20001 0xf2f0a1fe09c66683

vel_cross_node velKernel 1 15 20001 0xd6b0ae1b8e0fdaa5

end NavierStokes.Nonuniqueness.Shifted.Lower
