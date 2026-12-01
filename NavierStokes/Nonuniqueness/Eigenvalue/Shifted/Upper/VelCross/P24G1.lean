/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP24
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP24
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `16` to `31` of panel `24`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 24 16 20001 0xfaad2669a319bb9c

vel_cross_node velKernel 24 17 20001 0xbff47a6fb15f1922

vel_cross_node velKernel 24 18 20001 0xade2385f1b700d24

vel_cross_node velKernel 24 19 20001 0x01f068cd1a26eb46

vel_cross_node velKernel 24 20 20001 0xd3b2f5dd226b77d5

vel_cross_node velKernel 24 21 20001 0x3b0958bfb9fdb8f1

vel_cross_node velKernel 24 22 20001 0xd36fb368ce1ef68f

vel_cross_node velKernel 24 23 20001 0xe01d693e30fcf844

vel_cross_node velKernel 24 24 20001 0x636608dbb35da7ac

vel_cross_node velKernel 24 25 20001 0xc7a14dc8edd22afb

vel_cross_node velKernel 24 26 20001 0xbd2827bd053e45f0

vel_cross_node velKernel 24 27 20001 0xe651d6df0cb69735

vel_cross_node velKernel 24 28 20001 0x3ac6cd27a3c8f984

vel_cross_node velKernel 24 29 20001 0x1a6d872364eb87e6

vel_cross_node velKernel 24 30 20001 0xf174a5c219ad20c7

vel_cross_node velKernel 24 31 20001 0x2905d705b7523afc

end NavierStokes.Nonuniqueness.Shifted.Upper
