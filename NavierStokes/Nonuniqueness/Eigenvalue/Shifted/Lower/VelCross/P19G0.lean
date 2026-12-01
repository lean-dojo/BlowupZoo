/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP19
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP19
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `0` to `15` of panel `19`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 19 0 20001 0x6078c168e0ed4e89

vel_cross_node velKernel 19 1 20001 0x5f3e3a8455d70350

vel_cross_node velKernel 19 2 20001 0x4d86a39bdb04cf27

vel_cross_node velKernel 19 3 20001 0x02073d9fa4efda95

vel_cross_node velKernel 19 4 20001 0xf09b5ad2b658595d

vel_cross_node velKernel 19 5 20001 0x92648faca0ccc74d

vel_cross_node velKernel 19 6 20001 0x5787176304d46143

vel_cross_node velKernel 19 7 20001 0xc0afc5762b8fa8f0

vel_cross_node velKernel 19 8 20001 0xe34ade25fd22fdab

vel_cross_node velKernel 19 9 20001 0x2a97c1bbc5347e45

vel_cross_node velKernel 19 10 20001 0xdf2338f9908596ba

vel_cross_node velKernel 19 11 20001 0x66ba3dcaae496518

vel_cross_node velKernel 19 12 20001 0xf00b92b55317ab13

vel_cross_node velKernel 19 13 20001 0xccc184845f50fa28

vel_cross_node velKernel 19 14 20001 0xaeb7658760fd9d98

vel_cross_node velKernel 19 15 20001 0x7bdc8e301e5ca034

end NavierStokes.Nonuniqueness.Shifted.Lower
