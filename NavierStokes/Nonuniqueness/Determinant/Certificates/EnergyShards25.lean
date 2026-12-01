/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node250
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node251
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node252
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node253
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node254
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node255
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node256
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node257
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node258
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node259

/-!
# Energy shards: nodes 250 to 259

The checks of the nodes 250 to 259 (`Certificates/EnergyNodes/Node250` to `Node259`,
four kernel checks each) in one statement: at each node the weighted Gram values of every pair of
stored odd fields in each program group are within `2^k` of `2^k` times the stored values and
every row has square sum at most `2^342`. Written by
`Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- The stored sums of node `250 + i`. -/
def energyShardLitG25 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        energyShardLit250
      else
        energyShardLit251
    else
      if i < 3 then
        energyShardLit252
      else
        if i < 4 then
          energyShardLit253
        else
          energyShardLit254
  else
    if i < 7 then
      if i < 6 then
        energyShardLit255
      else
        energyShardLit256
    else
      if i < 8 then
        energyShardLit257
      else
        if i < 9 then
          energyShardLit258
        else
          energyShardLit259

/-- The scale of the stored sums of node `250 + i`. -/
def energyShardScaleG25 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        338
      else
        338
    else
      if i < 3 then
        337
      else
        if i < 4 then
          337
        else
          337
  else
    if i < 7 then
      if i < 6 then
        337
      else
        337
    else
      if i < 8 then
        336
      else
        if i < 9 then
          336
        else
          336

/-- For `i < 10`, the four energy program groups at global node `250 + i`
(nodes `250 ≤ j < 260`) have signed self-Gram values at most `energyShardR`.
Each of the `325` weighted pair sums differs from its stored value times
`2^(energyShardScaleG25 i)` by at most that same scale.
The index `25` labels the node shard; `c < 4` labels a program group. -/
theorem energyShards25_check {i : ℕ} (hi : i < 10) :
    ∀ c < 4, storedEnergyKernel.groupCheck (energyGroup c) (250 + i) energyShardR
      (energyShardScaleG25 i) (energyStoredGroup (energyShardLitG25 i) c) = true := by
  interval_cases i
  · intro c hc
    interval_cases c
    · exact energyShard250_check0
    · exact energyShard250_check1
    · exact energyShard250_check2
    · exact energyShard250_check3
  · intro c hc
    interval_cases c
    · exact energyShard251_check0
    · exact energyShard251_check1
    · exact energyShard251_check2
    · exact energyShard251_check3
  · intro c hc
    interval_cases c
    · exact energyShard252_check0
    · exact energyShard252_check1
    · exact energyShard252_check2
    · exact energyShard252_check3
  · intro c hc
    interval_cases c
    · exact energyShard253_check0
    · exact energyShard253_check1
    · exact energyShard253_check2
    · exact energyShard253_check3
  · intro c hc
    interval_cases c
    · exact energyShard254_check0
    · exact energyShard254_check1
    · exact energyShard254_check2
    · exact energyShard254_check3
  · intro c hc
    interval_cases c
    · exact energyShard255_check0
    · exact energyShard255_check1
    · exact energyShard255_check2
    · exact energyShard255_check3
  · intro c hc
    interval_cases c
    · exact energyShard256_check0
    · exact energyShard256_check1
    · exact energyShard256_check2
    · exact energyShard256_check3
  · intro c hc
    interval_cases c
    · exact energyShard257_check0
    · exact energyShard257_check1
    · exact energyShard257_check2
    · exact energyShard257_check3
  · intro c hc
    interval_cases c
    · exact energyShard258_check0
    · exact energyShard258_check1
    · exact energyShard258_check2
    · exact energyShard258_check3
  · intro c hc
    interval_cases c
    · exact energyShard259_check0
    · exact energyShard259_check1
    · exact energyShard259_check2
    · exact energyShard259_check3

end NavierStokes.Nonuniqueness.Determinant
