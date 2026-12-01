/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP32
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP32
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `16` to `31` of panel `32`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 32 16 20001 0x9a3aa32ee4fb682d

vel_cross_node velKernel 32 17 20001 0x34fbf5ee7c95cb2a

vel_cross_node velKernel 32 18 20001 0x99db7529e9b3457f

vel_cross_node velKernel 32 19 20001 0x2e8219ad6f5458a4

vel_cross_node velKernel 32 20 20001 0x1d097ac4341183f7

vel_cross_node velKernel 32 21 20001 0x090814509134a688

vel_cross_node velKernel 32 22 20001 0x4388b7636421bdae

vel_cross_node velKernel 32 23 20001 0xe04764e4ed84a0ce

vel_cross_node velKernel 32 24 20001 0x25904984495aba11

vel_cross_node velKernel 32 25 20001 0x55bfadc03a7578ab

vel_cross_node velKernel 32 26 20001 0xece3e3ad4ea39e9a

vel_cross_node velKernel 32 27 20001 0x5466854dabc7354f

vel_cross_node velKernel 32 28 20001 0xa8c5265025d1b836

vel_cross_node velKernel 32 29 20001 0x86df041aa14cd904

vel_cross_node velKernel 32 30 20001 0x0055433f19891fb9

vel_cross_node velKernel 32 31 20001 0x2964dc2a1e5a0eca

end NavierStokes.Nonuniqueness.Shifted.Lower
