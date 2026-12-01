/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node130
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node131
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node132
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node133
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node134
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node135
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node136
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node137
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node138
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node139

/-!
# Energy shards: nodes 130 to 139

The checks of the nodes 130 to 139 (`Certificates/EnergyNodes/Node130` to `Node139`,
four kernel checks each) in one statement: at each node the weighted Gram values of every pair of
stored odd fields in each program group are within `2^k` of `2^k` times the stored values and
every row has square sum at most `2^342` to `2^343`. Written by
`Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- The stored sums of node `130 + i`. -/
def energyShardLitG13 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        energyShardLit130
      else
        energyShardLit131
    else
      if i < 3 then
        energyShardLit132
      else
        if i < 4 then
          energyShardLit133
        else
          energyShardLit134
  else
    if i < 7 then
      if i < 6 then
        energyShardLit135
      else
        energyShardLit136
    else
      if i < 8 then
        energyShardLit137
      else
        if i < 9 then
          energyShardLit138
        else
          energyShardLit139

/-- The scale of the stored sums of node `130 + i`. -/
def energyShardScaleG13 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        364
      else
        365
    else
      if i < 3 then
        365
      else
        if i < 4 then
          365
        else
          365
  else
    if i < 7 then
      if i < 6 then
        366
      else
        366
    else
      if i < 8 then
        366
      else
        if i < 9 then
          366
        else
          366

/-- The bound of the square sums at node `130 + i`. -/
def energyShardRadG13 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        2 ^ 342
      else
        2 ^ 342
    else
      if i < 3 then
        2 ^ 342
      else
        if i < 4 then
          2 ^ 343
        else
          2 ^ 343
  else
    if i < 7 then
      if i < 6 then
        2 ^ 343
      else
        2 ^ 343
    else
      if i < 8 then
        2 ^ 343
      else
        if i < 9 then
          2 ^ 343
        else
          2 ^ 343

/-- For `i < 10`, the four energy program groups at global node `130 + i`
(nodes `130 ≤ j < 140`) have signed self-Gram values at most `(energyShardRadG13 i)`.
Each of the `325` weighted pair sums differs from its stored value times
`2^(energyShardScaleG13 i)` by at most that same scale.
The index `13` labels the node shard; `c < 4` labels a program group. -/
theorem energyShards13_check {i : ℕ} (hi : i < 10) :
    ∀ c < 4, storedEnergyKernel.groupCheck (energyGroup c) (130 + i) (energyShardRadG13 i)
      (energyShardScaleG13 i) (energyStoredGroup (energyShardLitG13 i) c) = true := by
  interval_cases i
  · intro c hc
    interval_cases c
    · exact energyShard130_check0
    · exact energyShard130_check1
    · exact energyShard130_check2
    · exact energyShard130_check3
  · intro c hc
    interval_cases c
    · exact energyShard131_check0
    · exact energyShard131_check1
    · exact energyShard131_check2
    · exact energyShard131_check3
  · intro c hc
    interval_cases c
    · exact energyShard132_check0
    · exact energyShard132_check1
    · exact energyShard132_check2
    · exact energyShard132_check3
  · intro c hc
    interval_cases c
    · exact energyShard133_check0
    · exact energyShard133_check1
    · exact energyShard133_check2
    · exact energyShard133_check3
  · intro c hc
    interval_cases c
    · exact energyShard134_check0
    · exact energyShard134_check1
    · exact energyShard134_check2
    · exact energyShard134_check3
  · intro c hc
    interval_cases c
    · exact energyShard135_check0
    · exact energyShard135_check1
    · exact energyShard135_check2
    · exact energyShard135_check3
  · intro c hc
    interval_cases c
    · exact energyShard136_check0
    · exact energyShard136_check1
    · exact energyShard136_check2
    · exact energyShard136_check3
  · intro c hc
    interval_cases c
    · exact energyShard137_check0
    · exact energyShard137_check1
    · exact energyShard137_check2
    · exact energyShard137_check3
  · intro c hc
    interval_cases c
    · exact energyShard138_check0
    · exact energyShard138_check1
    · exact energyShard138_check2
    · exact energyShard138_check3
  · intro c hc
    interval_cases c
    · exact energyShard139_check0
    · exact energyShard139_check1
    · exact energyShard139_check2
    · exact energyShard139_check3

end NavierStokes.Nonuniqueness.Determinant
