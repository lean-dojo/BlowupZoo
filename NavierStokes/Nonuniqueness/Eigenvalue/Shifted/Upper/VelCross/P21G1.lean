/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP21
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP21
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `16` to `31` of panel `21`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 21 16 20001 0xf745339ea99aba90

vel_cross_node velKernel 21 17 20001 0xf3c10ee7342737bc

vel_cross_node velKernel 21 18 20001 0xd7bc83cd2b79cf7b

vel_cross_node velKernel 21 19 20001 0x95951abcdee07a97

vel_cross_node velKernel 21 20 20001 0x90e46005596e3bc1

vel_cross_node velKernel 21 21 20001 0x4b0b37bafe3ea854

vel_cross_node velKernel 21 22 20001 0x2e2b9867bbcb31c9

vel_cross_node velKernel 21 23 20001 0x701ae07e060aa5b7

vel_cross_node velKernel 21 24 20001 0x4185bd742db1a297

vel_cross_node velKernel 21 25 20001 0xe53e76b2c7f5a1a5

vel_cross_node velKernel 21 26 20001 0xda9aacce89c52617

vel_cross_node velKernel 21 27 20001 0xc339e9b94b21e93c

vel_cross_node velKernel 21 28 20001 0x46b26df09769591b

vel_cross_node velKernel 21 29 20001 0x5befc2db11ed7d36

vel_cross_node velKernel 21 30 20001 0x32d3d71d4f85dbc9

vel_cross_node velKernel 21 31 20001 0xba1c641184099843

end NavierStokes.Nonuniqueness.Shifted.Upper
