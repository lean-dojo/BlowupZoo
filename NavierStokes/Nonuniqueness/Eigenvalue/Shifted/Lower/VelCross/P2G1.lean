/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP2
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `16` to `31` of panel `2`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 2 16 20001 0xb3aac5866e40eb98

vel_cross_node velKernel 2 17 20001 0x024281b1288f7f0a

vel_cross_node velKernel 2 18 20001 0x3c0a786f856ff738

vel_cross_node velKernel 2 19 20001 0x1652e44d78106816

vel_cross_node velKernel 2 20 20001 0x309764ba466e192e

vel_cross_node velKernel 2 21 20001 0x4646ad6939141c78

vel_cross_node velKernel 2 22 20001 0xe5899f614561253d

vel_cross_node velKernel 2 23 20001 0x3ad1ca6a4a1cf3a0

vel_cross_node velKernel 2 24 20001 0x3d0d3fae36552fce

vel_cross_node velKernel 2 25 20001 0xca07d0cae9d44be0

vel_cross_node velKernel 2 26 20001 0xe9507bdc408149f8

vel_cross_node velKernel 2 27 20001 0x96aea2e490329bc9

vel_cross_node velKernel 2 28 20001 0xc911c1a55434ac21

vel_cross_node velKernel 2 29 20001 0xa339765d6fdb8872

vel_cross_node velKernel 2 30 20001 0x4fb713207abc562f

vel_cross_node velKernel 2 31 20001 0x8a6b8bd22cca5154

end NavierStokes.Nonuniqueness.Shifted.Lower
