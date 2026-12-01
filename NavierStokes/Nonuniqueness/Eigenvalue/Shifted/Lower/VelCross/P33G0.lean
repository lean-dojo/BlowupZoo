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
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `0` to `15` of panel `33`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 33 0 20001 0x2284f66cc7f0b6f9

vel_cross_node velKernel 33 1 20001 0x15138977c21cd377

vel_cross_node velKernel 33 2 20001 0xfc72a25470f49871

vel_cross_node velKernel 33 3 20001 0x2e812ed24f84ea34

vel_cross_node velKernel 33 4 20001 0x34f78817c31258e5

vel_cross_node velKernel 33 5 20001 0x0e18bfd42309b8de

vel_cross_node velKernel 33 6 20001 0xe562729573bb8fd0

vel_cross_node velKernel 33 7 20001 0x9a35c56ae9a37f59

vel_cross_node velKernel 33 8 20001 0x1f83a914ddc0b2ef

vel_cross_node velKernel 33 9 20001 0x9e2777def9e0d5ef

vel_cross_node velKernel 33 10 20001 0x266afdf2a5151485

vel_cross_node velKernel 33 11 20001 0xbb46c30fc635b393

vel_cross_node velKernel 33 12 20001 0x28ac98af6c7f6d98

vel_cross_node velKernel 33 13 20001 0x08524c988bb2475d

vel_cross_node velKernel 33 14 20001 0x616bdeffa1f45b7f

vel_cross_node velKernel 33 15 20001 0x1811f00ff4bb99e2

end NavierStokes.Nonuniqueness.Shifted.Lower
