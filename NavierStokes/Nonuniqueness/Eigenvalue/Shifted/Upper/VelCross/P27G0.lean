/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP27
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP27
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `0` to `15` of panel `27`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 27 0 20001 0x1c12b61a79e5868d

vel_cross_node velKernel 27 1 20001 0x94fdda182b11d929

vel_cross_node velKernel 27 2 20001 0xa9e32e9c9eb33f76

vel_cross_node velKernel 27 3 20001 0x679437c5023c63ab

vel_cross_node velKernel 27 4 20001 0xbcece1c200b91d90

vel_cross_node velKernel 27 5 20001 0xd5e380713356a866

vel_cross_node velKernel 27 6 20001 0x77870bd4ede69b1b

vel_cross_node velKernel 27 7 20001 0xa4d0b3fab07b6e44

vel_cross_node velKernel 27 8 20001 0x35e488d92e064d3e

vel_cross_node velKernel 27 9 20001 0xe38de0cff44a0304

vel_cross_node velKernel 27 10 20001 0xafe1e9e81e2a9f8b

vel_cross_node velKernel 27 11 20001 0xe6f3b87c1ad645df

vel_cross_node velKernel 27 12 20001 0xbedc5899b08cfb34

vel_cross_node velKernel 27 13 20001 0x31db7d4b25937799

vel_cross_node velKernel 27 14 20001 0x16eee3bcf04c4bb5

vel_cross_node velKernel 27 15 20001 0xd0e76ccd1f22abc3

end NavierStokes.Nonuniqueness.Shifted.Upper
