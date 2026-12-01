/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node190
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node191
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node192
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node193
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node194
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node195
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node196
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node197
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node198
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node199

/-!
# Energy shards: nodes 190 to 199

The checks of the nodes 190 to 199 (`Certificates/EnergyNodes/Node190` to `Node199`,
four kernel checks each) in one statement: at each node the weighted Gram values of every pair of
stored odd fields in each program group are within `2^k` of `2^k` times the stored values and
every row has square sum at most `2^342`. Written by
`Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- The stored sums of node `190 + i`. -/
def energyShardLitG19 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        energyShardLit190
      else
        energyShardLit191
    else
      if i < 3 then
        energyShardLit192
      else
        if i < 4 then
          energyShardLit193
        else
          energyShardLit194
  else
    if i < 7 then
      if i < 6 then
        energyShardLit195
      else
        energyShardLit196
    else
      if i < 8 then
        energyShardLit197
      else
        if i < 9 then
          energyShardLit198
        else
          energyShardLit199

/-- The scale of the stored sums of node `190 + i`. -/
def energyShardScaleG19 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        350
      else
        350
    else
      if i < 3 then
        350
      else
        if i < 4 then
          350
        else
          349
  else
    if i < 7 then
      if i < 6 then
        349
      else
        349
    else
      if i < 8 then
        349
      else
        if i < 9 then
          348
        else
          348

/-- For `i < 10`, the four energy program groups at global node `190 + i`
(nodes `190 ≤ j < 200`) have signed self-Gram values at most `energyShardR`.
Each of the `325` weighted pair sums differs from its stored value times
`2^(energyShardScaleG19 i)` by at most that same scale.
The index `19` labels the node shard; `c < 4` labels a program group. -/
theorem energyShards19_check {i : ℕ} (hi : i < 10) :
    ∀ c < 4, storedEnergyKernel.groupCheck (energyGroup c) (190 + i) energyShardR
      (energyShardScaleG19 i) (energyStoredGroup (energyShardLitG19 i) c) = true := by
  interval_cases i
  · intro c hc
    interval_cases c
    · exact energyShard190_check0
    · exact energyShard190_check1
    · exact energyShard190_check2
    · exact energyShard190_check3
  · intro c hc
    interval_cases c
    · exact energyShard191_check0
    · exact energyShard191_check1
    · exact energyShard191_check2
    · exact energyShard191_check3
  · intro c hc
    interval_cases c
    · exact energyShard192_check0
    · exact energyShard192_check1
    · exact energyShard192_check2
    · exact energyShard192_check3
  · intro c hc
    interval_cases c
    · exact energyShard193_check0
    · exact energyShard193_check1
    · exact energyShard193_check2
    · exact energyShard193_check3
  · intro c hc
    interval_cases c
    · exact energyShard194_check0
    · exact energyShard194_check1
    · exact energyShard194_check2
    · exact energyShard194_check3
  · intro c hc
    interval_cases c
    · exact energyShard195_check0
    · exact energyShard195_check1
    · exact energyShard195_check2
    · exact energyShard195_check3
  · intro c hc
    interval_cases c
    · exact energyShard196_check0
    · exact energyShard196_check1
    · exact energyShard196_check2
    · exact energyShard196_check3
  · intro c hc
    interval_cases c
    · exact energyShard197_check0
    · exact energyShard197_check1
    · exact energyShard197_check2
    · exact energyShard197_check3
  · intro c hc
    interval_cases c
    · exact energyShard198_check0
    · exact energyShard198_check1
    · exact energyShard198_check2
    · exact energyShard198_check3
  · intro c hc
    interval_cases c
    · exact energyShard199_check0
    · exact energyShard199_check1
    · exact energyShard199_check2
    · exact energyShard199_check3

end NavierStokes.Nonuniqueness.Determinant
