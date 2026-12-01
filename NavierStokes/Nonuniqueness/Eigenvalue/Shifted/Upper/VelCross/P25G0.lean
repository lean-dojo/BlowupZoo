/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP25
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP25
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `0` to `15` of panel `25`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 25 0 20001 0x7f386ab3a6107f0f

vel_cross_node velKernel 25 1 20001 0x3b72eceeafb4d8f8

vel_cross_node velKernel 25 2 20001 0xc398b434b0a4d7bb

vel_cross_node velKernel 25 3 20001 0x1cbf203342bf9c98

vel_cross_node velKernel 25 4 20001 0xe8298ecd6db7f538

vel_cross_node velKernel 25 5 20001 0xe9d8ab4edcedcc9d

vel_cross_node velKernel 25 6 20001 0xad8432d23587ef53

vel_cross_node velKernel 25 7 20001 0x68852f84d88f9000

vel_cross_node velKernel 25 8 20001 0xdb45c0ce0deffbd7

vel_cross_node velKernel 25 9 20001 0x35b7900b148738cb

vel_cross_node velKernel 25 10 20001 0xf2792398322b4334

vel_cross_node velKernel 25 11 20001 0xd199435e013f3661

vel_cross_node velKernel 25 12 20001 0x28dc1c358c8ff29f

vel_cross_node velKernel 25 13 20001 0x85fcfdbbc8f565cf

vel_cross_node velKernel 25 14 20001 0x3dd460dbc8ef8723

vel_cross_node velKernel 25 15 20001 0xb78313241443250a

end NavierStokes.Nonuniqueness.Shifted.Upper
