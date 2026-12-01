/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node180
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node181
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node182
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node183
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node184
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node185
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node186
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node187
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node188
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node189

/-!
# Energy shards: nodes 180 to 189

The checks of the nodes 180 to 189 (`Certificates/EnergyNodes/Node180` to `Node189`,
four kernel checks each) in one statement: at each node the weighted Gram values of every pair of
stored odd fields in each program group are within `2^k` of `2^k` times the stored values and
every row has square sum at most `2^342`. Written by
`Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- The stored sums of node `180 + i`. -/
def energyShardLitG18 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        energyShardLit180
      else
        energyShardLit181
    else
      if i < 3 then
        energyShardLit182
      else
        if i < 4 then
          energyShardLit183
        else
          energyShardLit184
  else
    if i < 7 then
      if i < 6 then
        energyShardLit185
      else
        energyShardLit186
    else
      if i < 8 then
        energyShardLit187
      else
        if i < 9 then
          energyShardLit188
        else
          energyShardLit189

/-- The scale of the stored sums of node `180 + i`. -/
def energyShardScaleG18 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        353
      else
        353
    else
      if i < 3 then
        352
      else
        if i < 4 then
          352
        else
          352
  else
    if i < 7 then
      if i < 6 then
        352
      else
        351
    else
      if i < 8 then
        351
      else
        if i < 9 then
          351
        else
          351

/-- For `i < 10`, the four energy program groups at global node `180 + i`
(nodes `180 ≤ j < 190`) have signed self-Gram values at most `energyShardR`.
Each of the `325` weighted pair sums differs from its stored value times
`2^(energyShardScaleG18 i)` by at most that same scale.
The index `18` labels the node shard; `c < 4` labels a program group. -/
theorem energyShards18_check {i : ℕ} (hi : i < 10) :
    ∀ c < 4, storedEnergyKernel.groupCheck (energyGroup c) (180 + i) energyShardR
      (energyShardScaleG18 i) (energyStoredGroup (energyShardLitG18 i) c) = true := by
  interval_cases i
  · intro c hc
    interval_cases c
    · exact energyShard180_check0
    · exact energyShard180_check1
    · exact energyShard180_check2
    · exact energyShard180_check3
  · intro c hc
    interval_cases c
    · exact energyShard181_check0
    · exact energyShard181_check1
    · exact energyShard181_check2
    · exact energyShard181_check3
  · intro c hc
    interval_cases c
    · exact energyShard182_check0
    · exact energyShard182_check1
    · exact energyShard182_check2
    · exact energyShard182_check3
  · intro c hc
    interval_cases c
    · exact energyShard183_check0
    · exact energyShard183_check1
    · exact energyShard183_check2
    · exact energyShard183_check3
  · intro c hc
    interval_cases c
    · exact energyShard184_check0
    · exact energyShard184_check1
    · exact energyShard184_check2
    · exact energyShard184_check3
  · intro c hc
    interval_cases c
    · exact energyShard185_check0
    · exact energyShard185_check1
    · exact energyShard185_check2
    · exact energyShard185_check3
  · intro c hc
    interval_cases c
    · exact energyShard186_check0
    · exact energyShard186_check1
    · exact energyShard186_check2
    · exact energyShard186_check3
  · intro c hc
    interval_cases c
    · exact energyShard187_check0
    · exact energyShard187_check1
    · exact energyShard187_check2
    · exact energyShard187_check3
  · intro c hc
    interval_cases c
    · exact energyShard188_check0
    · exact energyShard188_check1
    · exact energyShard188_check2
    · exact energyShard188_check3
  · intro c hc
    interval_cases c
    · exact energyShard189_check0
    · exact energyShard189_check1
    · exact energyShard189_check2
    · exact energyShard189_check3

end NavierStokes.Nonuniqueness.Determinant
