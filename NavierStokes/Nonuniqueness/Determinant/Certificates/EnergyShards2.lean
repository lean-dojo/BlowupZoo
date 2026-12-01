/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node20
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node21
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node22
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node23
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node24
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node25
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node26
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node27
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node28
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node29

/-!
# Energy shards: nodes 20 to 29

The checks of the nodes 20 to 29 (`Certificates/EnergyNodes/Node20` to `Node29`,
four kernel checks each) in one statement: at each node the weighted Gram values of every pair of
stored odd fields in each program group are within `2^k` of `2^k` times the stored values and
every row has square sum at most `2^342`. Written by
`Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- The stored sums of node `20 + i`. -/
def energyShardLitG2 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        energyShardLit20
      else
        energyShardLit21
    else
      if i < 3 then
        energyShardLit22
      else
        if i < 4 then
          energyShardLit23
        else
          energyShardLit24
  else
    if i < 7 then
      if i < 6 then
        energyShardLit25
      else
        energyShardLit26
    else
      if i < 8 then
        energyShardLit27
      else
        if i < 9 then
          energyShardLit28
        else
          energyShardLit29

/-- The scale of the stored sums of node `20 + i`. -/
def energyShardScaleG2 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        354
      else
        354
    else
      if i < 3 then
        355
      else
        if i < 4 then
          355
        else
          355
  else
    if i < 7 then
      if i < 6 then
        355
      else
        355
    else
      if i < 8 then
        355
      else
        if i < 9 then
          356
        else
          356

/-- For `i < 10`, the four energy program groups at global node `20 + i`
(nodes `20 ≤ j < 30`) have signed self-Gram values at most `energyShardR`.
Each of the `325` weighted pair sums differs from its stored value times
`2^(energyShardScaleG2 i)` by at most that same scale.
The index `2` labels the node shard; `c < 4` labels a program group. -/
theorem energyShards2_check {i : ℕ} (hi : i < 10) :
    ∀ c < 4, storedEnergyKernel.groupCheck (energyGroup c) (20 + i) energyShardR
      (energyShardScaleG2 i) (energyStoredGroup (energyShardLitG2 i) c) = true := by
  interval_cases i
  · intro c hc
    interval_cases c
    · exact energyShard20_check0
    · exact energyShard20_check1
    · exact energyShard20_check2
    · exact energyShard20_check3
  · intro c hc
    interval_cases c
    · exact energyShard21_check0
    · exact energyShard21_check1
    · exact energyShard21_check2
    · exact energyShard21_check3
  · intro c hc
    interval_cases c
    · exact energyShard22_check0
    · exact energyShard22_check1
    · exact energyShard22_check2
    · exact energyShard22_check3
  · intro c hc
    interval_cases c
    · exact energyShard23_check0
    · exact energyShard23_check1
    · exact energyShard23_check2
    · exact energyShard23_check3
  · intro c hc
    interval_cases c
    · exact energyShard24_check0
    · exact energyShard24_check1
    · exact energyShard24_check2
    · exact energyShard24_check3
  · intro c hc
    interval_cases c
    · exact energyShard25_check0
    · exact energyShard25_check1
    · exact energyShard25_check2
    · exact energyShard25_check3
  · intro c hc
    interval_cases c
    · exact energyShard26_check0
    · exact energyShard26_check1
    · exact energyShard26_check2
    · exact energyShard26_check3
  · intro c hc
    interval_cases c
    · exact energyShard27_check0
    · exact energyShard27_check1
    · exact energyShard27_check2
    · exact energyShard27_check3
  · intro c hc
    interval_cases c
    · exact energyShard28_check0
    · exact energyShard28_check1
    · exact energyShard28_check2
    · exact energyShard28_check3
  · intro c hc
    interval_cases c
    · exact energyShard29_check0
    · exact energyShard29_check1
    · exact energyShard29_check2
    · exact energyShard29_check3

end NavierStokes.Nonuniqueness.Determinant
