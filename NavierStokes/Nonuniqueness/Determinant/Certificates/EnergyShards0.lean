/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node0
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node1
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node2
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node3
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node4
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node5
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node6
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node7
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node8
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node9

/-!
# Energy shards: nodes 0 to 9

The checks of the nodes 0 to 9 (`Certificates/EnergyNodes/Node0` to `Node9`,
four kernel checks each) in one statement: at each node the weighted Gram values of every pair of
stored odd fields in each program group are within `2^k` of `2^k` times the stored values and
every row has square sum at most `2^342`. Written by
`Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- The stored sums of node `0 + i`. -/
def energyShardLitG0 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        energyShardLit0
      else
        energyShardLit1
    else
      if i < 3 then
        energyShardLit2
      else
        if i < 4 then
          energyShardLit3
        else
          energyShardLit4
  else
    if i < 7 then
      if i < 6 then
        energyShardLit5
      else
        energyShardLit6
    else
      if i < 8 then
        energyShardLit7
      else
        if i < 9 then
          energyShardLit8
        else
          energyShardLit9

/-- The scale of the stored sums of node `0 + i`. -/
def energyShardScaleG0 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        0
      else
        340
    else
      if i < 3 then
        343
      else
        if i < 4 then
          346
        else
          347
  else
    if i < 7 then
      if i < 6 then
        348
      else
        349
    else
      if i < 8 then
        350
      else
        if i < 9 then
          350
        else
          351

/-- For `i < 10`, the four energy program groups at global node `0 + i`
(nodes `0 ≤ j < 10`) have signed self-Gram values at most `energyShardR`.
Each of the `325` weighted pair sums differs from its stored value times
`2^(energyShardScaleG0 i)` by at most that same scale.
The index `0` labels the node shard; `c < 4` labels a program group. -/
theorem energyShards0_check {i : ℕ} (hi : i < 10) :
    ∀ c < 4, storedEnergyKernel.groupCheck (energyGroup c) (0 + i) energyShardR
      (energyShardScaleG0 i) (energyStoredGroup (energyShardLitG0 i) c) = true := by
  interval_cases i
  · intro c hc
    interval_cases c
    · exact energyShard0_check0
    · exact energyShard0_check1
    · exact energyShard0_check2
    · exact energyShard0_check3
  · intro c hc
    interval_cases c
    · exact energyShard1_check0
    · exact energyShard1_check1
    · exact energyShard1_check2
    · exact energyShard1_check3
  · intro c hc
    interval_cases c
    · exact energyShard2_check0
    · exact energyShard2_check1
    · exact energyShard2_check2
    · exact energyShard2_check3
  · intro c hc
    interval_cases c
    · exact energyShard3_check0
    · exact energyShard3_check1
    · exact energyShard3_check2
    · exact energyShard3_check3
  · intro c hc
    interval_cases c
    · exact energyShard4_check0
    · exact energyShard4_check1
    · exact energyShard4_check2
    · exact energyShard4_check3
  · intro c hc
    interval_cases c
    · exact energyShard5_check0
    · exact energyShard5_check1
    · exact energyShard5_check2
    · exact energyShard5_check3
  · intro c hc
    interval_cases c
    · exact energyShard6_check0
    · exact energyShard6_check1
    · exact energyShard6_check2
    · exact energyShard6_check3
  · intro c hc
    interval_cases c
    · exact energyShard7_check0
    · exact energyShard7_check1
    · exact energyShard7_check2
    · exact energyShard7_check3
  · intro c hc
    interval_cases c
    · exact energyShard8_check0
    · exact energyShard8_check1
    · exact energyShard8_check2
    · exact energyShard8_check3
  · intro c hc
    interval_cases c
    · exact energyShard9_check0
    · exact energyShard9_check1
    · exact energyShard9_check2
    · exact energyShard9_check3

end NavierStokes.Nonuniqueness.Determinant
