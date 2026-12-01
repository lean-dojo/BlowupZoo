/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node280
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node281
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node282
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node283
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node284
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node285
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node286
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node287
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node288
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node289

/-!
# Energy shards: nodes 280 to 289

The checks of the nodes 280 to 289 (`Certificates/EnergyNodes/Node280` to `Node289`,
four kernel checks each) in one statement: at each node the weighted Gram values of every pair of
stored odd fields in each program group are within `2^k` of `2^k` times the stored values and
every row has square sum at most `2^342`. Written by
`Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- The stored sums of node `280 + i`. -/
def energyShardLitG28 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        energyShardLit280
      else
        energyShardLit281
    else
      if i < 3 then
        energyShardLit282
      else
        if i < 4 then
          energyShardLit283
        else
          energyShardLit284
  else
    if i < 7 then
      if i < 6 then
        energyShardLit285
      else
        energyShardLit286
    else
      if i < 8 then
        energyShardLit287
      else
        if i < 9 then
          energyShardLit288
        else
          energyShardLit289

/-- The scale of the stored sums of node `280 + i`. -/
def energyShardScaleG28 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        332
      else
        332
    else
      if i < 3 then
        331
      else
        if i < 4 then
          331
        else
          331
  else
    if i < 7 then
      if i < 6 then
        331
      else
        331
    else
      if i < 8 then
        331
      else
        if i < 9 then
          330
        else
          330

/-- For `i < 10`, the four energy program groups at global node `280 + i`
(nodes `280 ≤ j < 290`) have signed self-Gram values at most `energyShardR`.
Each of the `325` weighted pair sums differs from its stored value times
`2^(energyShardScaleG28 i)` by at most that same scale.
The index `28` labels the node shard; `c < 4` labels a program group. -/
theorem energyShards28_check {i : ℕ} (hi : i < 10) :
    ∀ c < 4, storedEnergyKernel.groupCheck (energyGroup c) (280 + i) energyShardR
      (energyShardScaleG28 i) (energyStoredGroup (energyShardLitG28 i) c) = true := by
  interval_cases i
  · intro c hc
    interval_cases c
    · exact energyShard280_check0
    · exact energyShard280_check1
    · exact energyShard280_check2
    · exact energyShard280_check3
  · intro c hc
    interval_cases c
    · exact energyShard281_check0
    · exact energyShard281_check1
    · exact energyShard281_check2
    · exact energyShard281_check3
  · intro c hc
    interval_cases c
    · exact energyShard282_check0
    · exact energyShard282_check1
    · exact energyShard282_check2
    · exact energyShard282_check3
  · intro c hc
    interval_cases c
    · exact energyShard283_check0
    · exact energyShard283_check1
    · exact energyShard283_check2
    · exact energyShard283_check3
  · intro c hc
    interval_cases c
    · exact energyShard284_check0
    · exact energyShard284_check1
    · exact energyShard284_check2
    · exact energyShard284_check3
  · intro c hc
    interval_cases c
    · exact energyShard285_check0
    · exact energyShard285_check1
    · exact energyShard285_check2
    · exact energyShard285_check3
  · intro c hc
    interval_cases c
    · exact energyShard286_check0
    · exact energyShard286_check1
    · exact energyShard286_check2
    · exact energyShard286_check3
  · intro c hc
    interval_cases c
    · exact energyShard287_check0
    · exact energyShard287_check1
    · exact energyShard287_check2
    · exact energyShard287_check3
  · intro c hc
    interval_cases c
    · exact energyShard288_check0
    · exact energyShard288_check1
    · exact energyShard288_check2
    · exact energyShard288_check3
  · intro c hc
    interval_cases c
    · exact energyShard289_check0
    · exact energyShard289_check1
    · exact energyShard289_check2
    · exact energyShard289_check3

end NavierStokes.Nonuniqueness.Determinant
