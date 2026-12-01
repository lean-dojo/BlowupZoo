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
# The cross kernel against the upper family's frozen velocities at nodes `16` to `31` of panel `31`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 31 16 20001 0xd7e4e4d843de21c7

vel_cross_node velKernel 31 17 20001 0x3f00aadfecc32cfb

vel_cross_node velKernel 31 18 20001 0x7e8ccf60223d2b90

vel_cross_node velKernel 31 19 20001 0xa5b60441f8e74cd2

vel_cross_node velKernel 31 20 20001 0x892e13348ce31eac

vel_cross_node velKernel 31 21 20001 0x3e390515acba23a9

vel_cross_node velKernel 31 22 20001 0xdddbff69d5e3efed

vel_cross_node velKernel 31 23 20001 0x2eec3c6ce7c06be3

vel_cross_node velKernel 31 24 20001 0x140d1c98f52a0087

vel_cross_node velKernel 31 25 20001 0x70b60f942458df53

vel_cross_node velKernel 31 26 20001 0x3e6a45b640242f45

vel_cross_node velKernel 31 27 20001 0x6c571375c31ff1a7

vel_cross_node velKernel 31 28 20001 0xd24a1cb012acc942

vel_cross_node velKernel 31 29 20001 0x572c0df1191ff096

vel_cross_node velKernel 31 30 20001 0xf709a30fd8cd7f62

vel_cross_node velKernel 31 31 20001 0x3454ebf575ff1ec6

end NavierStokes.Nonuniqueness.Shifted.Upper
