/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP33
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP33
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `0` to `15` of panel `33`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 33 0 20001 0xef663c827a3a83bd

vel_cross_node velKernel 33 1 20001 0xfd6c8dd9c287c02b

vel_cross_node velKernel 33 2 20001 0x59a42e7bf4a6a1d8

vel_cross_node velKernel 33 3 20001 0xac8d0e7a3e37004c

vel_cross_node velKernel 33 4 20001 0xd959433e2caacece

vel_cross_node velKernel 33 5 20001 0x15ed53d903ce844a

vel_cross_node velKernel 33 6 20001 0x583a596239553737

vel_cross_node velKernel 33 7 20001 0xcdeae7f617d9762b

vel_cross_node velKernel 33 8 20001 0x7373f0a15883999b

vel_cross_node velKernel 33 9 20001 0x7632ffa0c9f024b0

vel_cross_node velKernel 33 10 20001 0xbf47967f7c0e5308

vel_cross_node velKernel 33 11 20001 0x169266d8aad87cb9

vel_cross_node velKernel 33 12 20001 0x2438c622d66c55cf

vel_cross_node velKernel 33 13 20001 0x8b1becb867f8f345

vel_cross_node velKernel 33 14 20001 0xc72f33194721e63a

vel_cross_node velKernel 33 15 20001 0xbe55b777de464a95

end NavierStokes.Nonuniqueness.Shifted.Upper
