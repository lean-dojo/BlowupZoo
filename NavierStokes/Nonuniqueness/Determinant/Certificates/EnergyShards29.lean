/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node290
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node291
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node292
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node293
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node294
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node295
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node296
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node297
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node298
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node299

/-!
# Energy shards: nodes 290 to 299

The checks of the nodes 290 to 299 (`Certificates/EnergyNodes/Node290` to `Node299`,
four kernel checks each) in one statement: at each node the weighted Gram values of every pair of
stored odd fields in each program group are within `2^k` of `2^k` times the stored values and
every row has square sum at most `2^342`. Written by
`Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- The stored sums of node `290 + i`. -/
def energyShardLitG29 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        energyShardLit290
      else
        energyShardLit291
    else
      if i < 3 then
        energyShardLit292
      else
        if i < 4 then
          energyShardLit293
        else
          energyShardLit294
  else
    if i < 7 then
      if i < 6 then
        energyShardLit295
      else
        energyShardLit296
    else
      if i < 8 then
        energyShardLit297
      else
        if i < 9 then
          energyShardLit298
        else
          energyShardLit299

/-- The scale of the stored sums of node `290 + i`. -/
def energyShardScaleG29 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        330
      else
        330
    else
      if i < 3 then
        330
      else
        if i < 4 then
          329
        else
          329
  else
    if i < 7 then
      if i < 6 then
        329
      else
        328
    else
      if i < 8 then
        328
      else
        if i < 9 then
          328
        else
          327

/-- For `i < 10`, the four energy program groups at global node `290 + i`
(nodes `290 ≤ j < 300`) have signed self-Gram values at most `energyShardR`.
Each of the `325` weighted pair sums differs from its stored value times
`2^(energyShardScaleG29 i)` by at most that same scale.
The index `29` labels the node shard; `c < 4` labels a program group. -/
theorem energyShards29_check {i : ℕ} (hi : i < 10) :
    ∀ c < 4, storedEnergyKernel.groupCheck (energyGroup c) (290 + i) energyShardR
      (energyShardScaleG29 i) (energyStoredGroup (energyShardLitG29 i) c) = true := by
  interval_cases i
  · intro c hc
    interval_cases c
    · exact energyShard290_check0
    · exact energyShard290_check1
    · exact energyShard290_check2
    · exact energyShard290_check3
  · intro c hc
    interval_cases c
    · exact energyShard291_check0
    · exact energyShard291_check1
    · exact energyShard291_check2
    · exact energyShard291_check3
  · intro c hc
    interval_cases c
    · exact energyShard292_check0
    · exact energyShard292_check1
    · exact energyShard292_check2
    · exact energyShard292_check3
  · intro c hc
    interval_cases c
    · exact energyShard293_check0
    · exact energyShard293_check1
    · exact energyShard293_check2
    · exact energyShard293_check3
  · intro c hc
    interval_cases c
    · exact energyShard294_check0
    · exact energyShard294_check1
    · exact energyShard294_check2
    · exact energyShard294_check3
  · intro c hc
    interval_cases c
    · exact energyShard295_check0
    · exact energyShard295_check1
    · exact energyShard295_check2
    · exact energyShard295_check3
  · intro c hc
    interval_cases c
    · exact energyShard296_check0
    · exact energyShard296_check1
    · exact energyShard296_check2
    · exact energyShard296_check3
  · intro c hc
    interval_cases c
    · exact energyShard297_check0
    · exact energyShard297_check1
    · exact energyShard297_check2
    · exact energyShard297_check3
  · intro c hc
    interval_cases c
    · exact energyShard298_check0
    · exact energyShard298_check1
    · exact energyShard298_check2
    · exact energyShard298_check3
  · intro c hc
    interval_cases c
    · exact energyShard299_check0
    · exact energyShard299_check1
    · exact energyShard299_check2
    · exact energyShard299_check3

end NavierStokes.Nonuniqueness.Determinant
