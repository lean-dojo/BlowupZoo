/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP31
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP31
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `0` to `15` of panel `31`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 31 0 20001 0x77a28df26aed43fd

vel_cross_node velKernel 31 1 20001 0x177c215ba64a73aa

vel_cross_node velKernel 31 2 20001 0x5171d6eab59d730d

vel_cross_node velKernel 31 3 20001 0xfd6a49a0b143e17e

vel_cross_node velKernel 31 4 20001 0xbfde520e4153bf0e

vel_cross_node velKernel 31 5 20001 0xba4194fc48e37850

vel_cross_node velKernel 31 6 20001 0xd4c5bd50bc8a092d

vel_cross_node velKernel 31 7 20001 0xece37231a067e89a

vel_cross_node velKernel 31 8 20001 0xa6ccca22cf55ba29

vel_cross_node velKernel 31 9 20001 0x2254ff622aef2393

vel_cross_node velKernel 31 10 20001 0xf98a94364afbd9bf

vel_cross_node velKernel 31 11 20001 0x27ba5cbffa8e8268

vel_cross_node velKernel 31 12 20001 0x3b1179ef0793eccc

vel_cross_node velKernel 31 13 20001 0x96a428a86f40bf25

vel_cross_node velKernel 31 14 20001 0xc15eb90d8a2d2739

vel_cross_node velKernel 31 15 20001 0xe237f1a92a95a3c4

end NavierStokes.Nonuniqueness.Shifted.Upper
