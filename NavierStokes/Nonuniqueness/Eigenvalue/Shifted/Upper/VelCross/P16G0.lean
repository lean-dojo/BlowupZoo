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
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `0` to `15` of panel `16`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 16 0 20001 0x71e70c75a1d444a2

vel_cross_node velKernel 16 1 20001 0x542ce8c271fa8f64

vel_cross_node velKernel 16 2 20001 0x5243be86e5b10b42

vel_cross_node velKernel 16 3 20001 0xe4208d3074e35b4d

vel_cross_node velKernel 16 4 20001 0xa18a8c6d7743f060

vel_cross_node velKernel 16 5 20001 0x2f15d89e0947c803

vel_cross_node velKernel 16 6 20001 0x1650896b7aa025fe

vel_cross_node velKernel 16 7 20001 0x5bb74cbfa567b55a

vel_cross_node velKernel 16 8 20001 0x1f4eee761e72eb6b

vel_cross_node velKernel 16 9 20001 0xdecd4d9317747dd7

vel_cross_node velKernel 16 10 20001 0xf3e8a664ecd01e1b

vel_cross_node velKernel 16 11 20001 0xb26182038b1cccbb

vel_cross_node velKernel 16 12 20001 0x7167319d1d55a0ab

vel_cross_node velKernel 16 13 20001 0x4a5e446cba7d0da6

vel_cross_node velKernel 16 14 20001 0x3c92b117a1b9225d

vel_cross_node velKernel 16 15 20001 0x08ad34817b931f6b

end NavierStokes.Nonuniqueness.Shifted.Upper
