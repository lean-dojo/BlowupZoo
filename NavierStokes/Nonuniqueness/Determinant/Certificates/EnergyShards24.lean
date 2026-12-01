/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node240
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node241
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node242
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node243
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node244
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node245
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node246
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node247
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node248
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node249

/-!
# Energy shards: nodes 240 to 249

The checks of the nodes 240 to 249 (`Certificates/EnergyNodes/Node240` to `Node249`,
four kernel checks each) in one statement: at each node the weighted Gram values of every pair of
stored odd fields in each program group are within `2^k` of `2^k` times the stored values and
every row has square sum at most `2^342`. Written by
`Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- The stored sums of node `240 + i`. -/
def energyShardLitG24 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        energyShardLit240
      else
        energyShardLit241
    else
      if i < 3 then
        energyShardLit242
      else
        if i < 4 then
          energyShardLit243
        else
          energyShardLit244
  else
    if i < 7 then
      if i < 6 then
        energyShardLit245
      else
        energyShardLit246
    else
      if i < 8 then
        energyShardLit247
      else
        if i < 9 then
          energyShardLit248
        else
          energyShardLit249

/-- The scale of the stored sums of node `240 + i`. -/
def energyShardScaleG24 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        340
      else
        340
    else
      if i < 3 then
        340
      else
        if i < 4 then
          339
        else
          339
  else
    if i < 7 then
      if i < 6 then
        339
      else
        339
    else
      if i < 8 then
        339
      else
        if i < 9 then
          338
        else
          338

/-- For `i < 10`, the four energy program groups at global node `240 + i`
(nodes `240 ≤ j < 250`) have signed self-Gram values at most `energyShardR`.
Each of the `325` weighted pair sums differs from its stored value times
`2^(energyShardScaleG24 i)` by at most that same scale.
The index `24` labels the node shard; `c < 4` labels a program group. -/
theorem energyShards24_check {i : ℕ} (hi : i < 10) :
    ∀ c < 4, storedEnergyKernel.groupCheck (energyGroup c) (240 + i) energyShardR
      (energyShardScaleG24 i) (energyStoredGroup (energyShardLitG24 i) c) = true := by
  interval_cases i
  · intro c hc
    interval_cases c
    · exact energyShard240_check0
    · exact energyShard240_check1
    · exact energyShard240_check2
    · exact energyShard240_check3
  · intro c hc
    interval_cases c
    · exact energyShard241_check0
    · exact energyShard241_check1
    · exact energyShard241_check2
    · exact energyShard241_check3
  · intro c hc
    interval_cases c
    · exact energyShard242_check0
    · exact energyShard242_check1
    · exact energyShard242_check2
    · exact energyShard242_check3
  · intro c hc
    interval_cases c
    · exact energyShard243_check0
    · exact energyShard243_check1
    · exact energyShard243_check2
    · exact energyShard243_check3
  · intro c hc
    interval_cases c
    · exact energyShard244_check0
    · exact energyShard244_check1
    · exact energyShard244_check2
    · exact energyShard244_check3
  · intro c hc
    interval_cases c
    · exact energyShard245_check0
    · exact energyShard245_check1
    · exact energyShard245_check2
    · exact energyShard245_check3
  · intro c hc
    interval_cases c
    · exact energyShard246_check0
    · exact energyShard246_check1
    · exact energyShard246_check2
    · exact energyShard246_check3
  · intro c hc
    interval_cases c
    · exact energyShard247_check0
    · exact energyShard247_check1
    · exact energyShard247_check2
    · exact energyShard247_check3
  · intro c hc
    interval_cases c
    · exact energyShard248_check0
    · exact energyShard248_check1
    · exact energyShard248_check2
    · exact energyShard248_check3
  · intro c hc
    interval_cases c
    · exact energyShard249_check0
    · exact energyShard249_check1
    · exact energyShard249_check2
    · exact energyShard249_check3

end NavierStokes.Nonuniqueness.Determinant
