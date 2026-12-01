/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP16
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP16
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `16` to `31` of panel `16`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 16 16 20001 0xeafb79b6b7ea0524

vel_cross_node velKernel 16 17 20001 0xc4493981747cc615

vel_cross_node velKernel 16 18 20001 0x3e1202d5d06f986e

vel_cross_node velKernel 16 19 20001 0x7759e5f1e9e520c0

vel_cross_node velKernel 16 20 20001 0x7bde127ca77aa355

vel_cross_node velKernel 16 21 20001 0x5b4c409e0e6bf22c

vel_cross_node velKernel 16 22 20001 0xe58889e6dde825b7

vel_cross_node velKernel 16 23 20001 0x980e0d740eb923f7

vel_cross_node velKernel 16 24 20001 0xc9d067d059ef46ee

vel_cross_node velKernel 16 25 20001 0xc7993fb30e319310

vel_cross_node velKernel 16 26 20001 0x2a5f51f321f4fcb8

vel_cross_node velKernel 16 27 20001 0xd7f8978b07ebc3bb

vel_cross_node velKernel 16 28 20001 0x4ff2c3bbb908bd7c

vel_cross_node velKernel 16 29 20001 0x32916f530548ac76

vel_cross_node velKernel 16 30 20001 0x34ebe21771a30d4f

vel_cross_node velKernel 16 31 20001 0x15f8683123ad65fc

end NavierStokes.Nonuniqueness.Shifted.Lower
