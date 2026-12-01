/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP8
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP8
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `16` to `31` of panel `8`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 8 16 20001 0xaf1be9fbf7edf62e

vel_cross_node velKernel 8 17 20001 0x5f53761c1a069aca

vel_cross_node velKernel 8 18 20001 0x2f451f044b4ab662

vel_cross_node velKernel 8 19 20001 0xb34ae2084713b890

vel_cross_node velKernel 8 20 20001 0x6209ca1bcd920390

vel_cross_node velKernel 8 21 20001 0xa103e84942da9614

vel_cross_node velKernel 8 22 20001 0xaeac2c6006e201a3

vel_cross_node velKernel 8 23 20001 0xc9b181f1600e8e26

vel_cross_node velKernel 8 24 20001 0x34b07b27af7eb92f

vel_cross_node velKernel 8 25 20001 0xbd45e4734e46ffb5

vel_cross_node velKernel 8 26 20001 0x627c01141db92b9e

vel_cross_node velKernel 8 27 20001 0x064d06ad620a1eb0

vel_cross_node velKernel 8 28 20001 0x73f575368459adde

vel_cross_node velKernel 8 29 20001 0xc57d40d80ac835e2

vel_cross_node velKernel 8 30 20001 0xd6a8eb2a5b688498

vel_cross_node velKernel 8 31 20001 0x40c2a2bf13900042

end NavierStokes.Nonuniqueness.Shifted.Lower
