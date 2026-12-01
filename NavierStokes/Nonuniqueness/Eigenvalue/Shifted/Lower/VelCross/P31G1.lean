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
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `16` to `31` of panel `31`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 31 16 20001 0x55db98ffd526bfed

vel_cross_node velKernel 31 17 20001 0x8ba014eac0ec0aa2

vel_cross_node velKernel 31 18 20001 0x6832d33bc54b1b31

vel_cross_node velKernel 31 19 20001 0xd289b1f28afd3371

vel_cross_node velKernel 31 20 20001 0xfa29f64b999c85c4

vel_cross_node velKernel 31 21 20001 0xdb73ef79dac5ae7e

vel_cross_node velKernel 31 22 20001 0x8b7aec5d1cbc3da2

vel_cross_node velKernel 31 23 20001 0x4362ae4462c4347b

vel_cross_node velKernel 31 24 20001 0x888ee3d12086682b

vel_cross_node velKernel 31 25 20001 0x2c4ce27951788d8e

vel_cross_node velKernel 31 26 20001 0x93ed791bc24a18fc

vel_cross_node velKernel 31 27 20001 0xd5ab7abc50879977

vel_cross_node velKernel 31 28 20001 0x62cd3aed2f9b2698

vel_cross_node velKernel 31 29 20001 0xa540c51570d6aa99

vel_cross_node velKernel 31 30 20001 0xbed49acfe2686624

vel_cross_node velKernel 31 31 20001 0xffd4e07b3b12e324

end NavierStokes.Nonuniqueness.Shifted.Lower
