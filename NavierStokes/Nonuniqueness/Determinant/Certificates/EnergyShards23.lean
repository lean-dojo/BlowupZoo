/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node230
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node231
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node232
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node233
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node234
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node235
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node236
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node237
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node238
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node239

/-!
# Energy shards: nodes 230 to 239

The checks of the nodes 230 to 239 (`Certificates/EnergyNodes/Node230` to `Node239`,
four kernel checks each) in one statement: at each node the weighted Gram values of every pair of
stored odd fields in each program group are within `2^k` of `2^k` times the stored values and
every row has square sum at most `2^342`. Written by
`Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- The stored sums of node `230 + i`. -/
def energyShardLitG23 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        energyShardLit230
      else
        energyShardLit231
    else
      if i < 3 then
        energyShardLit232
      else
        if i < 4 then
          energyShardLit233
        else
          energyShardLit234
  else
    if i < 7 then
      if i < 6 then
        energyShardLit235
      else
        energyShardLit236
    else
      if i < 8 then
        energyShardLit237
      else
        if i < 9 then
          energyShardLit238
        else
          energyShardLit239

/-- The scale of the stored sums of node `230 + i`. -/
def energyShardScaleG23 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        342
      else
        342
    else
      if i < 3 then
        342
      else
        if i < 4 then
          341
        else
          341
  else
    if i < 7 then
      if i < 6 then
        341
      else
        341
    else
      if i < 8 then
        341
      else
        if i < 9 then
          340
        else
          340

/-- For `i < 10`, the four energy program groups at global node `230 + i`
(nodes `230 ≤ j < 240`) have signed self-Gram values at most `energyShardR`.
Each of the `325` weighted pair sums differs from its stored value times
`2^(energyShardScaleG23 i)` by at most that same scale.
The index `23` labels the node shard; `c < 4` labels a program group. -/
theorem energyShards23_check {i : ℕ} (hi : i < 10) :
    ∀ c < 4, storedEnergyKernel.groupCheck (energyGroup c) (230 + i) energyShardR
      (energyShardScaleG23 i) (energyStoredGroup (energyShardLitG23 i) c) = true := by
  interval_cases i
  · intro c hc
    interval_cases c
    · exact energyShard230_check0
    · exact energyShard230_check1
    · exact energyShard230_check2
    · exact energyShard230_check3
  · intro c hc
    interval_cases c
    · exact energyShard231_check0
    · exact energyShard231_check1
    · exact energyShard231_check2
    · exact energyShard231_check3
  · intro c hc
    interval_cases c
    · exact energyShard232_check0
    · exact energyShard232_check1
    · exact energyShard232_check2
    · exact energyShard232_check3
  · intro c hc
    interval_cases c
    · exact energyShard233_check0
    · exact energyShard233_check1
    · exact energyShard233_check2
    · exact energyShard233_check3
  · intro c hc
    interval_cases c
    · exact energyShard234_check0
    · exact energyShard234_check1
    · exact energyShard234_check2
    · exact energyShard234_check3
  · intro c hc
    interval_cases c
    · exact energyShard235_check0
    · exact energyShard235_check1
    · exact energyShard235_check2
    · exact energyShard235_check3
  · intro c hc
    interval_cases c
    · exact energyShard236_check0
    · exact energyShard236_check1
    · exact energyShard236_check2
    · exact energyShard236_check3
  · intro c hc
    interval_cases c
    · exact energyShard237_check0
    · exact energyShard237_check1
    · exact energyShard237_check2
    · exact energyShard237_check3
  · intro c hc
    interval_cases c
    · exact energyShard238_check0
    · exact energyShard238_check1
    · exact energyShard238_check2
    · exact energyShard238_check3
  · intro c hc
    interval_cases c
    · exact energyShard239_check0
    · exact energyShard239_check1
    · exact energyShard239_check2
    · exact energyShard239_check3

end NavierStokes.Nonuniqueness.Determinant
