/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node10
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node11
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node12
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node13
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node14
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node15
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node16
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node17
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node18
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node19

/-!
# Energy shards: nodes 10 to 19

The checks of the nodes 10 to 19 (`Certificates/EnergyNodes/Node10` to `Node19`,
four kernel checks each) in one statement: at each node the weighted Gram values of every pair of
stored odd fields in each program group are within `2^k` of `2^k` times the stored values and
every row has square sum at most `2^342`. Written by
`Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- The stored sums of node `10 + i`. -/
def energyShardLitG1 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        energyShardLit10
      else
        energyShardLit11
    else
      if i < 3 then
        energyShardLit12
      else
        if i < 4 then
          energyShardLit13
        else
          energyShardLit14
  else
    if i < 7 then
      if i < 6 then
        energyShardLit15
      else
        energyShardLit16
    else
      if i < 8 then
        energyShardLit17
      else
        if i < 9 then
          energyShardLit18
        else
          energyShardLit19

/-- The scale of the stored sums of node `10 + i`. -/
def energyShardScaleG1 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        351
      else
        352
    else
      if i < 3 then
        352
      else
        if i < 4 then
          353
        else
          353
  else
    if i < 7 then
      if i < 6 then
        353
      else
        353
    else
      if i < 8 then
        354
      else
        if i < 9 then
          354
        else
          354

/-- For `i < 10`, the four energy program groups at global node `10 + i`
(nodes `10 ≤ j < 20`) have signed self-Gram values at most `energyShardR`.
Each of the `325` weighted pair sums differs from its stored value times
`2^(energyShardScaleG1 i)` by at most that same scale.
The index `1` labels the node shard; `c < 4` labels a program group. -/
theorem energyShards1_check {i : ℕ} (hi : i < 10) :
    ∀ c < 4, storedEnergyKernel.groupCheck (energyGroup c) (10 + i) energyShardR
      (energyShardScaleG1 i) (energyStoredGroup (energyShardLitG1 i) c) = true := by
  interval_cases i
  · intro c hc
    interval_cases c
    · exact energyShard10_check0
    · exact energyShard10_check1
    · exact energyShard10_check2
    · exact energyShard10_check3
  · intro c hc
    interval_cases c
    · exact energyShard11_check0
    · exact energyShard11_check1
    · exact energyShard11_check2
    · exact energyShard11_check3
  · intro c hc
    interval_cases c
    · exact energyShard12_check0
    · exact energyShard12_check1
    · exact energyShard12_check2
    · exact energyShard12_check3
  · intro c hc
    interval_cases c
    · exact energyShard13_check0
    · exact energyShard13_check1
    · exact energyShard13_check2
    · exact energyShard13_check3
  · intro c hc
    interval_cases c
    · exact energyShard14_check0
    · exact energyShard14_check1
    · exact energyShard14_check2
    · exact energyShard14_check3
  · intro c hc
    interval_cases c
    · exact energyShard15_check0
    · exact energyShard15_check1
    · exact energyShard15_check2
    · exact energyShard15_check3
  · intro c hc
    interval_cases c
    · exact energyShard16_check0
    · exact energyShard16_check1
    · exact energyShard16_check2
    · exact energyShard16_check3
  · intro c hc
    interval_cases c
    · exact energyShard17_check0
    · exact energyShard17_check1
    · exact energyShard17_check2
    · exact energyShard17_check3
  · intro c hc
    interval_cases c
    · exact energyShard18_check0
    · exact energyShard18_check1
    · exact energyShard18_check2
    · exact energyShard18_check3
  · intro c hc
    interval_cases c
    · exact energyShard19_check0
    · exact energyShard19_check1
    · exact energyShard19_check2
    · exact energyShard19_check3

end NavierStokes.Nonuniqueness.Determinant
