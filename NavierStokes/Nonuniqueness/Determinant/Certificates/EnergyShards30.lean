/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node300
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node301
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node302
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node303
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node304

/-!
# Energy shards: nodes 300 to 304

The checks of the nodes 300 to 304 (`Certificates/EnergyNodes/Node300` to `Node304`,
four kernel checks each) in one statement: at each node the weighted Gram values of every pair of
stored odd fields in each program group are within `2^k` of `2^k` times the stored values and
every row has square sum at most `2^342`. Written by
`Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- The stored sums of node `300 + i`. -/
def energyShardLitG30 (i : ℕ) : ℕ :=
  if i < 2 then
    if i < 1 then
      energyShardLit300
    else
      energyShardLit301
  else
    if i < 3 then
      energyShardLit302
    else
      if i < 4 then
        energyShardLit303
      else
        energyShardLit304

/-- The scale of the stored sums of node `300 + i`. -/
def energyShardScaleG30 (i : ℕ) : ℕ :=
  if i < 2 then
    if i < 1 then
      326
    else
      326
  else
    if i < 3 then
      324
    else
      if i < 4 then
        322
      else
        319

/-- For `i < 5`, the four energy program groups at global node `300 + i`
(nodes `300 ≤ j < 305`) have signed self-Gram values at most `energyShardR`.
Each of the `325` weighted pair sums differs from its stored value times
`2^(energyShardScaleG30 i)` by at most that same scale.
The index `30` labels the node shard; `c < 4` labels a program group. -/
theorem energyShards30_check {i : ℕ} (hi : i < 5) :
    ∀ c < 4, storedEnergyKernel.groupCheck (energyGroup c) (300 + i) energyShardR
      (energyShardScaleG30 i) (energyStoredGroup (energyShardLitG30 i) c) = true := by
  interval_cases i
  · intro c hc
    interval_cases c
    · exact energyShard300_check0
    · exact energyShard300_check1
    · exact energyShard300_check2
    · exact energyShard300_check3
  · intro c hc
    interval_cases c
    · exact energyShard301_check0
    · exact energyShard301_check1
    · exact energyShard301_check2
    · exact energyShard301_check3
  · intro c hc
    interval_cases c
    · exact energyShard302_check0
    · exact energyShard302_check1
    · exact energyShard302_check2
    · exact energyShard302_check3
  · intro c hc
    interval_cases c
    · exact energyShard303_check0
    · exact energyShard303_check1
    · exact energyShard303_check2
    · exact energyShard303_check3
  · intro c hc
    interval_cases c
    · exact energyShard304_check0
    · exact energyShard304_check1
    · exact energyShard304_check2
    · exact energyShard304_check3

end NavierStokes.Nonuniqueness.Determinant
