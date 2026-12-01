/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyShards.Part0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyShards.Part1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyShards.Part2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyShards.Part3
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyShards.Part4
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyShards.Part5
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyShards.Part6
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyShards.Part7
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyShards.Part8
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyShards.Part9
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyShards.Part10
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyShards.Part11
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyShards.Part12
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyShards.Part13
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyShards.Part14
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyShards.Part15
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyShards.Part16
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyShards.Part17
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyShards.Part18
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyShards.Part19
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyShards.Part20
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyShards.Part21
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyShards.Part22
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyShards.Part23
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyShards.Part24
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyShards.Part25
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyShards.Part26
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyShards.Part27
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyShards.Part28
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyShards.Part29
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyShards.Part30

/-!
# The energy shards of the upper family

The stored sums of the node `j ≤ 304` of the shifted fields of the upper endpoint
(`energyShardLitN j`, at the scale `2^(energyShardScaleN j)`), the bound `energyShardRadN j ≤ 2^344`
of the square sums of its rows, and the check of every node (`energyShard_check`). Written by
`Computation/Shifted/energy-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics Determinant

/-- The stored sums of node `j`. -/
def energyShardLitN (j : ℕ) : ℕ :=
  match j / 10 with
  | 0 => energyShardLitG0 (j % 10)
  | 1 => energyShardLitG1 (j % 10)
  | 2 => energyShardLitG2 (j % 10)
  | 3 => energyShardLitG3 (j % 10)
  | 4 => energyShardLitG4 (j % 10)
  | 5 => energyShardLitG5 (j % 10)
  | 6 => energyShardLitG6 (j % 10)
  | 7 => energyShardLitG7 (j % 10)
  | 8 => energyShardLitG8 (j % 10)
  | 9 => energyShardLitG9 (j % 10)
  | 10 => energyShardLitG10 (j % 10)
  | 11 => energyShardLitG11 (j % 10)
  | 12 => energyShardLitG12 (j % 10)
  | 13 => energyShardLitG13 (j % 10)
  | 14 => energyShardLitG14 (j % 10)
  | 15 => energyShardLitG15 (j % 10)
  | 16 => energyShardLitG16 (j % 10)
  | 17 => energyShardLitG17 (j % 10)
  | 18 => energyShardLitG18 (j % 10)
  | 19 => energyShardLitG19 (j % 10)
  | 20 => energyShardLitG20 (j % 10)
  | 21 => energyShardLitG21 (j % 10)
  | 22 => energyShardLitG22 (j % 10)
  | 23 => energyShardLitG23 (j % 10)
  | 24 => energyShardLitG24 (j % 10)
  | 25 => energyShardLitG25 (j % 10)
  | 26 => energyShardLitG26 (j % 10)
  | 27 => energyShardLitG27 (j % 10)
  | 28 => energyShardLitG28 (j % 10)
  | 29 => energyShardLitG29 (j % 10)
  | _ => energyShardLitG30 (j % 10)

/-- The scale of the stored sums of node `j`. -/
def energyShardScaleN (j : ℕ) : ℕ :=
  match j / 10 with
  | 0 => energyShardScaleG0 (j % 10)
  | 1 => energyShardScaleG1 (j % 10)
  | 2 => energyShardScaleG2 (j % 10)
  | 3 => energyShardScaleG3 (j % 10)
  | 4 => energyShardScaleG4 (j % 10)
  | 5 => energyShardScaleG5 (j % 10)
  | 6 => energyShardScaleG6 (j % 10)
  | 7 => energyShardScaleG7 (j % 10)
  | 8 => energyShardScaleG8 (j % 10)
  | 9 => energyShardScaleG9 (j % 10)
  | 10 => energyShardScaleG10 (j % 10)
  | 11 => energyShardScaleG11 (j % 10)
  | 12 => energyShardScaleG12 (j % 10)
  | 13 => energyShardScaleG13 (j % 10)
  | 14 => energyShardScaleG14 (j % 10)
  | 15 => energyShardScaleG15 (j % 10)
  | 16 => energyShardScaleG16 (j % 10)
  | 17 => energyShardScaleG17 (j % 10)
  | 18 => energyShardScaleG18 (j % 10)
  | 19 => energyShardScaleG19 (j % 10)
  | 20 => energyShardScaleG20 (j % 10)
  | 21 => energyShardScaleG21 (j % 10)
  | 22 => energyShardScaleG22 (j % 10)
  | 23 => energyShardScaleG23 (j % 10)
  | 24 => energyShardScaleG24 (j % 10)
  | 25 => energyShardScaleG25 (j % 10)
  | 26 => energyShardScaleG26 (j % 10)
  | 27 => energyShardScaleG27 (j % 10)
  | 28 => energyShardScaleG28 (j % 10)
  | 29 => energyShardScaleG29 (j % 10)
  | _ => energyShardScaleG30 (j % 10)

/-- The bound of the square sums of the rows at node `j`. -/
def energyShardRadN (j : ℕ) : ℕ :=
  match j / 10 with
  | 0 => energyShardR
  | 1 => energyShardR
  | 2 => energyShardR
  | 3 => energyShardR
  | 4 => energyShardR
  | 5 => energyShardR
  | 6 => energyShardR
  | 7 => energyShardR
  | 8 => energyShardR
  | 9 => energyShardR
  | 10 => energyShardR
  | 11 => energyShardR
  | 12 => energyShardR
  | 13 => energyShardRadG13 (j % 10)
  | 14 => energyShardRadG14 (j % 10)
  | 15 => energyShardRadG15 (j % 10)
  | 16 => energyShardR
  | 17 => energyShardR
  | 18 => energyShardR
  | 19 => energyShardR
  | 20 => energyShardR
  | 21 => energyShardR
  | 22 => energyShardR
  | 23 => energyShardR
  | 24 => energyShardR
  | 25 => energyShardR
  | 26 => energyShardR
  | 27 => energyShardR
  | 28 => energyShardR
  | 29 => energyShardR
  | _ => energyShardR

/-- The square sums of the rows are at most `2^344`. -/
theorem energyShardRadN_le : ∀ j < 305, energyShardRadN j ≤ 2 ^ 344 := by
  decide +kernel

/-- **The checks of every node.** -/
theorem energyShard_check {j : ℕ} (hj : j < 305) :
    ∀ c < 4, (energyKernel energyDataTable).groupCheck (energyGroup c) j (energyShardRadN j)
      (energyShardScaleN j) (energyStoredGroup (energyShardLitN j) c) = true := by
  unfold energyShardLitN energyShardScaleN energyShardRadN
  have hg : j / 10 < 31 := by omega
  interval_cases hq : j / 10
  · have := energyShards0_check (show j % 10 < 10 by omega)
    rwa [show 0 + j % 10 = j by omega] at this
  · have := energyShards1_check (show j % 10 < 10 by omega)
    rwa [show 10 + j % 10 = j by omega] at this
  · have := energyShards2_check (show j % 10 < 10 by omega)
    rwa [show 20 + j % 10 = j by omega] at this
  · have := energyShards3_check (show j % 10 < 10 by omega)
    rwa [show 30 + j % 10 = j by omega] at this
  · have := energyShards4_check (show j % 10 < 10 by omega)
    rwa [show 40 + j % 10 = j by omega] at this
  · have := energyShards5_check (show j % 10 < 10 by omega)
    rwa [show 50 + j % 10 = j by omega] at this
  · have := energyShards6_check (show j % 10 < 10 by omega)
    rwa [show 60 + j % 10 = j by omega] at this
  · have := energyShards7_check (show j % 10 < 10 by omega)
    rwa [show 70 + j % 10 = j by omega] at this
  · have := energyShards8_check (show j % 10 < 10 by omega)
    rwa [show 80 + j % 10 = j by omega] at this
  · have := energyShards9_check (show j % 10 < 10 by omega)
    rwa [show 90 + j % 10 = j by omega] at this
  · have := energyShards10_check (show j % 10 < 10 by omega)
    rwa [show 100 + j % 10 = j by omega] at this
  · have := energyShards11_check (show j % 10 < 10 by omega)
    rwa [show 110 + j % 10 = j by omega] at this
  · have := energyShards12_check (show j % 10 < 10 by omega)
    rwa [show 120 + j % 10 = j by omega] at this
  · have := energyShards13_check (show j % 10 < 10 by omega)
    rwa [show 130 + j % 10 = j by omega] at this
  · have := energyShards14_check (show j % 10 < 10 by omega)
    rwa [show 140 + j % 10 = j by omega] at this
  · have := energyShards15_check (show j % 10 < 10 by omega)
    rwa [show 150 + j % 10 = j by omega] at this
  · have := energyShards16_check (show j % 10 < 10 by omega)
    rwa [show 160 + j % 10 = j by omega] at this
  · have := energyShards17_check (show j % 10 < 10 by omega)
    rwa [show 170 + j % 10 = j by omega] at this
  · have := energyShards18_check (show j % 10 < 10 by omega)
    rwa [show 180 + j % 10 = j by omega] at this
  · have := energyShards19_check (show j % 10 < 10 by omega)
    rwa [show 190 + j % 10 = j by omega] at this
  · have := energyShards20_check (show j % 10 < 10 by omega)
    rwa [show 200 + j % 10 = j by omega] at this
  · have := energyShards21_check (show j % 10 < 10 by omega)
    rwa [show 210 + j % 10 = j by omega] at this
  · have := energyShards22_check (show j % 10 < 10 by omega)
    rwa [show 220 + j % 10 = j by omega] at this
  · have := energyShards23_check (show j % 10 < 10 by omega)
    rwa [show 230 + j % 10 = j by omega] at this
  · have := energyShards24_check (show j % 10 < 10 by omega)
    rwa [show 240 + j % 10 = j by omega] at this
  · have := energyShards25_check (show j % 10 < 10 by omega)
    rwa [show 250 + j % 10 = j by omega] at this
  · have := energyShards26_check (show j % 10 < 10 by omega)
    rwa [show 260 + j % 10 = j by omega] at this
  · have := energyShards27_check (show j % 10 < 10 by omega)
    rwa [show 270 + j % 10 = j by omega] at this
  · have := energyShards28_check (show j % 10 < 10 by omega)
    rwa [show 280 + j % 10 = j by omega] at this
  · have := energyShards29_check (show j % 10 < 10 by omega)
    rwa [show 290 + j % 10 = j by omega] at this
  · have := energyShards30_check (show j % 10 < 5 by omega)
    rwa [show 300 + j % 10 = j by omega] at this

end NavierStokes.Nonuniqueness.Shifted.Upper
