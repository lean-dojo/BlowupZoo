/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP14
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP14
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `0` to `15` of panel `14`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 14 0 20001 0x82ad4c238cfcf9d0

vel_cross_node velKernel 14 1 20001 0x9ce2142fb2740017

vel_cross_node velKernel 14 2 20001 0xee5eb2ca8752c0df

vel_cross_node velKernel 14 3 20001 0x765d7f202ee3be01

vel_cross_node velKernel 14 4 20001 0x5842fe25ed10ba3e

vel_cross_node velKernel 14 5 20001 0x30c46dbf14bce363

vel_cross_node velKernel 14 6 20001 0x001b67e281e1d0b4

vel_cross_node velKernel 14 7 20001 0xfbd17038c5eb6cba

vel_cross_node velKernel 14 8 20001 0x7f95ade076830de7

vel_cross_node velKernel 14 9 20001 0x8468c5bdf9cf6a96

vel_cross_node velKernel 14 10 20001 0xb6e73cfb2613e1bf

vel_cross_node velKernel 14 11 20001 0x68e7c2437fab0d2e

vel_cross_node velKernel 14 12 20001 0xb0a1931352d65175

vel_cross_node velKernel 14 13 20001 0xa11ef6cda07c35d5

vel_cross_node velKernel 14 14 20001 0xa21f62b8e017b343

vel_cross_node velKernel 14 15 20001 0xdda7b733989c92a2

end NavierStokes.Nonuniqueness.Shifted.Lower
