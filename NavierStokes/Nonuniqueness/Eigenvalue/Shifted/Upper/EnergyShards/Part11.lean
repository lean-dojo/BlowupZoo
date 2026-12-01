/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node110
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node111
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node112
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node113
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node114
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node115
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node116
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node117
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node118
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node119

/-!
# Energy shards of the upper family: nodes 110 to 119

The checks of the nodes 110 to 119 (`EnergyNodes.Node110` to `Node119`, four kernel checks each) in
one statement: at each node the weighted Gram values of every pair of shifted fields of the upper
endpoint in each program group are within `2^k` of `2^k` times the stored values and every row has
square sum at most `2^342`. Written by `Computation/Shifted/energy-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics Determinant

/-- The stored sums of node `110 + i`. -/
def energyShardLitG11 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        energyShardLit110
      else
        energyShardLit111
    else
      if i < 3 then
        energyShardLit112
      else
        if i < 4 then
          energyShardLit113
        else
          energyShardLit114
  else
    if i < 7 then
      if i < 6 then
        energyShardLit115
      else
        energyShardLit116
    else
      if i < 8 then
        energyShardLit117
      else
        if i < 9 then
          energyShardLit118
        else
          energyShardLit119

/-- The scale of the stored sums of node `110 + i`. -/
def energyShardScaleG11 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        359
      else
        359
    else
      if i < 3 then
        359
      else
        if i < 4 then
          360
        else
          360
  else
    if i < 7 then
      if i < 6 then
        360
      else
        361
    else
      if i < 8 then
        361
      else
        if i < 9 then
          361
        else
          361

/-- The checks of the nodes `110` to `119`. -/
theorem energyShards11_check {i : ℕ} (hi : i < 10) :
    ∀ c < 4, (energyKernel energyDataTable).groupCheck (energyGroup c) (110 + i)
      energyShardR (energyShardScaleG11 i)
      (energyStoredGroup (energyShardLitG11 i) c) = true := by
  interval_cases i
  · intro c hc
    interval_cases c
    · exact energyShard110_check0
    · exact energyShard110_check1
    · exact energyShard110_check2
    · exact energyShard110_check3
  · intro c hc
    interval_cases c
    · exact energyShard111_check0
    · exact energyShard111_check1
    · exact energyShard111_check2
    · exact energyShard111_check3
  · intro c hc
    interval_cases c
    · exact energyShard112_check0
    · exact energyShard112_check1
    · exact energyShard112_check2
    · exact energyShard112_check3
  · intro c hc
    interval_cases c
    · exact energyShard113_check0
    · exact energyShard113_check1
    · exact energyShard113_check2
    · exact energyShard113_check3
  · intro c hc
    interval_cases c
    · exact energyShard114_check0
    · exact energyShard114_check1
    · exact energyShard114_check2
    · exact energyShard114_check3
  · intro c hc
    interval_cases c
    · exact energyShard115_check0
    · exact energyShard115_check1
    · exact energyShard115_check2
    · exact energyShard115_check3
  · intro c hc
    interval_cases c
    · exact energyShard116_check0
    · exact energyShard116_check1
    · exact energyShard116_check2
    · exact energyShard116_check3
  · intro c hc
    interval_cases c
    · exact energyShard117_check0
    · exact energyShard117_check1
    · exact energyShard117_check2
    · exact energyShard117_check3
  · intro c hc
    interval_cases c
    · exact energyShard118_check0
    · exact energyShard118_check1
    · exact energyShard118_check2
    · exact energyShard118_check3
  · intro c hc
    interval_cases c
    · exact energyShard119_check0
    · exact energyShard119_check1
    · exact energyShard119_check2
    · exact energyShard119_check3

end NavierStokes.Nonuniqueness.Shifted.Upper
