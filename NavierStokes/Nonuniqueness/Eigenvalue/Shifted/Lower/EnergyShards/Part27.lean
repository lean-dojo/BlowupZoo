/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.EnergyNodes.Node270
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.EnergyNodes.Node271
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.EnergyNodes.Node272
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.EnergyNodes.Node273
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.EnergyNodes.Node274
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.EnergyNodes.Node275
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.EnergyNodes.Node276
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.EnergyNodes.Node277
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.EnergyNodes.Node278
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.EnergyNodes.Node279

/-!
# Energy shards of the lower family: nodes 270 to 279

The checks of the nodes 270 to 279 (`EnergyNodes.Node270` to `Node279`, four kernel checks each) in
one statement: at each node the weighted Gram values of every pair of shifted fields of the lower
endpoint in each program group are within `2^k` of `2^k` times the stored values and every row has
square sum at most `2^342`. Written by `Computation/Shifted/energy-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics Determinant

/-- The stored sums of node `270 + i`. -/
def energyShardLitG27 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        energyShardLit270
      else
        energyShardLit271
    else
      if i < 3 then
        energyShardLit272
      else
        if i < 4 then
          energyShardLit273
        else
          energyShardLit274
  else
    if i < 7 then
      if i < 6 then
        energyShardLit275
      else
        energyShardLit276
    else
      if i < 8 then
        energyShardLit277
      else
        if i < 9 then
          energyShardLit278
        else
          energyShardLit279

/-- The scale of the stored sums of node `270 + i`. -/
def energyShardScaleG27 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        333
      else
        333
    else
      if i < 3 then
        332
      else
        if i < 4 then
          332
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
        330
      else
        if i < 9 then
          330
        else
          329

/-- The checks of the nodes `270` to `279`. -/
theorem energyShards27_check {i : ℕ} (hi : i < 10) :
    ∀ c < 4, (energyKernel energyDataTable).groupCheck (energyGroup c) (270 + i)
      energyShardR (energyShardScaleG27 i)
      (energyStoredGroup (energyShardLitG27 i) c) = true := by
  interval_cases i
  · intro c hc
    interval_cases c
    · exact energyShard270_check0
    · exact energyShard270_check1
    · exact energyShard270_check2
    · exact energyShard270_check3
  · intro c hc
    interval_cases c
    · exact energyShard271_check0
    · exact energyShard271_check1
    · exact energyShard271_check2
    · exact energyShard271_check3
  · intro c hc
    interval_cases c
    · exact energyShard272_check0
    · exact energyShard272_check1
    · exact energyShard272_check2
    · exact energyShard272_check3
  · intro c hc
    interval_cases c
    · exact energyShard273_check0
    · exact energyShard273_check1
    · exact energyShard273_check2
    · exact energyShard273_check3
  · intro c hc
    interval_cases c
    · exact energyShard274_check0
    · exact energyShard274_check1
    · exact energyShard274_check2
    · exact energyShard274_check3
  · intro c hc
    interval_cases c
    · exact energyShard275_check0
    · exact energyShard275_check1
    · exact energyShard275_check2
    · exact energyShard275_check3
  · intro c hc
    interval_cases c
    · exact energyShard276_check0
    · exact energyShard276_check1
    · exact energyShard276_check2
    · exact energyShard276_check3
  · intro c hc
    interval_cases c
    · exact energyShard277_check0
    · exact energyShard277_check1
    · exact energyShard277_check2
    · exact energyShard277_check3
  · intro c hc
    interval_cases c
    · exact energyShard278_check0
    · exact energyShard278_check1
    · exact energyShard278_check2
    · exact energyShard278_check3
  · intro c hc
    interval_cases c
    · exact energyShard279_check0
    · exact energyShard279_check1
    · exact energyShard279_check2
    · exact energyShard279_check3

end NavierStokes.Nonuniqueness.Shifted.Lower
