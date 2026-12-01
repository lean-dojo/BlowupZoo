/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP20
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP20
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `0` to `15` of panel `20`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 20 0 20001 0x3262ca6d11f418e7

vel_cross_node velKernel 20 1 20001 0x8eef56829b0903d9

vel_cross_node velKernel 20 2 20001 0xe474126571c74665

vel_cross_node velKernel 20 3 20001 0xfc35e5cd7e108cea

vel_cross_node velKernel 20 4 20001 0xf38700157f9dad81

vel_cross_node velKernel 20 5 20001 0x604606bd6bb57728

vel_cross_node velKernel 20 6 20001 0xcb5af9cb6b808676

vel_cross_node velKernel 20 7 20001 0xf8fe06734434ed7d

vel_cross_node velKernel 20 8 20001 0x98305695a7456a1a

vel_cross_node velKernel 20 9 20001 0xd29defdc4b64a6df

vel_cross_node velKernel 20 10 20001 0x73f62079bc0e7cac

vel_cross_node velKernel 20 11 20001 0x4d7385c03cc26399

vel_cross_node velKernel 20 12 20001 0xc79abde2bc57975f

vel_cross_node velKernel 20 13 20001 0x3b75400d17ec322d

vel_cross_node velKernel 20 14 20001 0x3d9d067e24e4232e

vel_cross_node velKernel 20 15 20001 0xabf978c56651b41e

end NavierStokes.Nonuniqueness.Shifted.Lower
