/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node210
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node211
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node212
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node213
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node214
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node215
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node216
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node217
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node218
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node219

/-!
# Energy shards: nodes 210 to 219

The checks of the nodes 210 to 219 (`Certificates/EnergyNodes/Node210` to `Node219`,
four kernel checks each) in one statement: at each node the weighted Gram values of every pair of
stored odd fields in each program group are within `2^k` of `2^k` times the stored values and
every row has square sum at most `2^342`. Written by
`Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- The stored sums of node `210 + i`. -/
def energyShardLitG21 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        energyShardLit210
      else
        energyShardLit211
    else
      if i < 3 then
        energyShardLit212
      else
        if i < 4 then
          energyShardLit213
        else
          energyShardLit214
  else
    if i < 7 then
      if i < 6 then
        energyShardLit215
      else
        energyShardLit216
    else
      if i < 8 then
        energyShardLit217
      else
        if i < 9 then
          energyShardLit218
        else
          energyShardLit219

/-- The scale of the stored sums of node `210 + i`. -/
def energyShardScaleG21 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        346
      else
        346
    else
      if i < 3 then
        346
      else
        if i < 4 then
          345
        else
          345
  else
    if i < 7 then
      if i < 6 then
        345
      else
        345
    else
      if i < 8 then
        345
      else
        if i < 9 then
          344
        else
          344

/-- For `i < 10`, the four energy program groups at global node `210 + i`
(nodes `210 ≤ j < 220`) have signed self-Gram values at most `energyShardR`.
Each of the `325` weighted pair sums differs from its stored value times
`2^(energyShardScaleG21 i)` by at most that same scale.
The index `21` labels the node shard; `c < 4` labels a program group. -/
theorem energyShards21_check {i : ℕ} (hi : i < 10) :
    ∀ c < 4, storedEnergyKernel.groupCheck (energyGroup c) (210 + i) energyShardR
      (energyShardScaleG21 i) (energyStoredGroup (energyShardLitG21 i) c) = true := by
  interval_cases i
  · intro c hc
    interval_cases c
    · exact energyShard210_check0
    · exact energyShard210_check1
    · exact energyShard210_check2
    · exact energyShard210_check3
  · intro c hc
    interval_cases c
    · exact energyShard211_check0
    · exact energyShard211_check1
    · exact energyShard211_check2
    · exact energyShard211_check3
  · intro c hc
    interval_cases c
    · exact energyShard212_check0
    · exact energyShard212_check1
    · exact energyShard212_check2
    · exact energyShard212_check3
  · intro c hc
    interval_cases c
    · exact energyShard213_check0
    · exact energyShard213_check1
    · exact energyShard213_check2
    · exact energyShard213_check3
  · intro c hc
    interval_cases c
    · exact energyShard214_check0
    · exact energyShard214_check1
    · exact energyShard214_check2
    · exact energyShard214_check3
  · intro c hc
    interval_cases c
    · exact energyShard215_check0
    · exact energyShard215_check1
    · exact energyShard215_check2
    · exact energyShard215_check3
  · intro c hc
    interval_cases c
    · exact energyShard216_check0
    · exact energyShard216_check1
    · exact energyShard216_check2
    · exact energyShard216_check3
  · intro c hc
    interval_cases c
    · exact energyShard217_check0
    · exact energyShard217_check1
    · exact energyShard217_check2
    · exact energyShard217_check3
  · intro c hc
    interval_cases c
    · exact energyShard218_check0
    · exact energyShard218_check1
    · exact energyShard218_check2
    · exact energyShard218_check3
  · intro c hc
    interval_cases c
    · exact energyShard219_check0
    · exact energyShard219_check1
    · exact energyShard219_check2
    · exact energyShard219_check3

end NavierStokes.Nonuniqueness.Determinant
