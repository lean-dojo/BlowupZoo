/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node100
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node101
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node102
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node103
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node104
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node105
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node106
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node107
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node108
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node109

/-!
# Energy shards: nodes 100 to 109

The checks of the nodes 100 to 109 (`Certificates/EnergyNodes/Node100` to `Node109`,
four kernel checks each) in one statement: at each node the weighted Gram values of every pair of
stored odd fields in each program group are within `2^k` of `2^k` times the stored values and
every row has square sum at most `2^342`. Written by
`Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- The stored sums of node `100 + i`. -/
def energyShardLitG10 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        energyShardLit100
      else
        energyShardLit101
    else
      if i < 3 then
        energyShardLit102
      else
        if i < 4 then
          energyShardLit103
        else
          energyShardLit104
  else
    if i < 7 then
      if i < 6 then
        energyShardLit105
      else
        energyShardLit106
    else
      if i < 8 then
        energyShardLit107
      else
        if i < 9 then
          energyShardLit108
        else
          energyShardLit109

/-- The scale of the stored sums of node `100 + i`. -/
def energyShardScaleG10 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        357
      else
        357
    else
      if i < 3 then
        357
      else
        if i < 4 then
          358
        else
          358
  else
    if i < 7 then
      if i < 6 then
        358
      else
        359
    else
      if i < 8 then
        359
      else
        if i < 9 then
          359
        else
          359

/-- For `i < 10`, the four energy program groups at global node `100 + i`
(nodes `100 ≤ j < 110`) have signed self-Gram values at most `energyShardR`.
Each of the `325` weighted pair sums differs from its stored value times
`2^(energyShardScaleG10 i)` by at most that same scale.
The index `10` labels the node shard; `c < 4` labels a program group. -/
theorem energyShards10_check {i : ℕ} (hi : i < 10) :
    ∀ c < 4, storedEnergyKernel.groupCheck (energyGroup c) (100 + i) energyShardR
      (energyShardScaleG10 i) (energyStoredGroup (energyShardLitG10 i) c) = true := by
  interval_cases i
  · intro c hc
    interval_cases c
    · exact energyShard100_check0
    · exact energyShard100_check1
    · exact energyShard100_check2
    · exact energyShard100_check3
  · intro c hc
    interval_cases c
    · exact energyShard101_check0
    · exact energyShard101_check1
    · exact energyShard101_check2
    · exact energyShard101_check3
  · intro c hc
    interval_cases c
    · exact energyShard102_check0
    · exact energyShard102_check1
    · exact energyShard102_check2
    · exact energyShard102_check3
  · intro c hc
    interval_cases c
    · exact energyShard103_check0
    · exact energyShard103_check1
    · exact energyShard103_check2
    · exact energyShard103_check3
  · intro c hc
    interval_cases c
    · exact energyShard104_check0
    · exact energyShard104_check1
    · exact energyShard104_check2
    · exact energyShard104_check3
  · intro c hc
    interval_cases c
    · exact energyShard105_check0
    · exact energyShard105_check1
    · exact energyShard105_check2
    · exact energyShard105_check3
  · intro c hc
    interval_cases c
    · exact energyShard106_check0
    · exact energyShard106_check1
    · exact energyShard106_check2
    · exact energyShard106_check3
  · intro c hc
    interval_cases c
    · exact energyShard107_check0
    · exact energyShard107_check1
    · exact energyShard107_check2
    · exact energyShard107_check3
  · intro c hc
    interval_cases c
    · exact energyShard108_check0
    · exact energyShard108_check1
    · exact energyShard108_check2
    · exact energyShard108_check3
  · intro c hc
    interval_cases c
    · exact energyShard109_check0
    · exact energyShard109_check1
    · exact energyShard109_check2
    · exact energyShard109_check3

end NavierStokes.Nonuniqueness.Determinant
