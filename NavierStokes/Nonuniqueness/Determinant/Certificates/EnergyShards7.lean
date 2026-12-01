/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node70
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node71
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node72
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node73
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node74
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node75
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node76
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node77
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node78
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node79

/-!
# Energy shards: nodes 70 to 79

The checks of the nodes 70 to 79 (`Certificates/EnergyNodes/Node70` to `Node79`,
four kernel checks each) in one statement: at each node the weighted Gram values of every pair of
stored odd fields in each program group are within `2^k` of `2^k` times the stored values and
every row has square sum at most `2^342`. Written by
`Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- The stored sums of node `70 + i`. -/
def energyShardLitG7 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        energyShardLit70
      else
        energyShardLit71
    else
      if i < 3 then
        energyShardLit72
      else
        if i < 4 then
          energyShardLit73
        else
          energyShardLit74
  else
    if i < 7 then
      if i < 6 then
        energyShardLit75
      else
        energyShardLit76
    else
      if i < 8 then
        energyShardLit77
      else
        if i < 9 then
          energyShardLit78
        else
          energyShardLit79

/-- The scale of the stored sums of node `70 + i`. -/
def energyShardScaleG7 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        358
      else
        358
    else
      if i < 3 then
        358
      else
        if i < 4 then
          358
        else
          358
  else
    if i < 7 then
      if i < 6 then
        358
      else
        358
    else
      if i < 8 then
        358
      else
        if i < 9 then
          358
        else
          358

/-- For `i < 10`, the four energy program groups at global node `70 + i`
(nodes `70 ≤ j < 80`) have signed self-Gram values at most `energyShardR`.
Each of the `325` weighted pair sums differs from its stored value times
`2^(energyShardScaleG7 i)` by at most that same scale.
The index `7` labels the node shard; `c < 4` labels a program group. -/
theorem energyShards7_check {i : ℕ} (hi : i < 10) :
    ∀ c < 4, storedEnergyKernel.groupCheck (energyGroup c) (70 + i) energyShardR
      (energyShardScaleG7 i) (energyStoredGroup (energyShardLitG7 i) c) = true := by
  interval_cases i
  · intro c hc
    interval_cases c
    · exact energyShard70_check0
    · exact energyShard70_check1
    · exact energyShard70_check2
    · exact energyShard70_check3
  · intro c hc
    interval_cases c
    · exact energyShard71_check0
    · exact energyShard71_check1
    · exact energyShard71_check2
    · exact energyShard71_check3
  · intro c hc
    interval_cases c
    · exact energyShard72_check0
    · exact energyShard72_check1
    · exact energyShard72_check2
    · exact energyShard72_check3
  · intro c hc
    interval_cases c
    · exact energyShard73_check0
    · exact energyShard73_check1
    · exact energyShard73_check2
    · exact energyShard73_check3
  · intro c hc
    interval_cases c
    · exact energyShard74_check0
    · exact energyShard74_check1
    · exact energyShard74_check2
    · exact energyShard74_check3
  · intro c hc
    interval_cases c
    · exact energyShard75_check0
    · exact energyShard75_check1
    · exact energyShard75_check2
    · exact energyShard75_check3
  · intro c hc
    interval_cases c
    · exact energyShard76_check0
    · exact energyShard76_check1
    · exact energyShard76_check2
    · exact energyShard76_check3
  · intro c hc
    interval_cases c
    · exact energyShard77_check0
    · exact energyShard77_check1
    · exact energyShard77_check2
    · exact energyShard77_check3
  · intro c hc
    interval_cases c
    · exact energyShard78_check0
    · exact energyShard78_check1
    · exact energyShard78_check2
    · exact energyShard78_check3
  · intro c hc
    interval_cases c
    · exact energyShard79_check0
    · exact energyShard79_check1
    · exact energyShard79_check2
    · exact energyShard79_check3

end NavierStokes.Nonuniqueness.Determinant
