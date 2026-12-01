/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node220
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node221
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node222
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node223
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node224
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node225
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node226
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node227
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node228
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node229

/-!
# Energy shards of the upper family: nodes 220 to 229

The checks of the nodes 220 to 229 (`EnergyNodes.Node220` to `Node229`, four kernel checks each) in
one statement: at each node the weighted Gram values of every pair of shifted fields of the upper
endpoint in each program group are within `2^k` of `2^k` times the stored values and every row has
square sum at most `2^342`. Written by `Computation/Shifted/energy-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics Determinant

/-- The stored sums of node `220 + i`. -/
def energyShardLitG22 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        energyShardLit220
      else
        energyShardLit221
    else
      if i < 3 then
        energyShardLit222
      else
        if i < 4 then
          energyShardLit223
        else
          energyShardLit224
  else
    if i < 7 then
      if i < 6 then
        energyShardLit225
      else
        energyShardLit226
    else
      if i < 8 then
        energyShardLit227
      else
        if i < 9 then
          energyShardLit228
        else
          energyShardLit229

/-- The scale of the stored sums of node `220 + i`. -/
def energyShardScaleG22 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        345
      else
        345
    else
      if i < 3 then
        345
      else
        if i < 4 then
          345
        else
          344
  else
    if i < 7 then
      if i < 6 then
        344
      else
        344
    else
      if i < 8 then
        344
      else
        if i < 9 then
          344
        else
          343

/-- The checks of the nodes `220` to `229`. -/
theorem energyShards22_check {i : ℕ} (hi : i < 10) :
    ∀ c < 4, (energyKernel energyDataTable).groupCheck (energyGroup c) (220 + i)
      energyShardR (energyShardScaleG22 i)
      (energyStoredGroup (energyShardLitG22 i) c) = true := by
  interval_cases i
  · intro c hc
    interval_cases c
    · exact energyShard220_check0
    · exact energyShard220_check1
    · exact energyShard220_check2
    · exact energyShard220_check3
  · intro c hc
    interval_cases c
    · exact energyShard221_check0
    · exact energyShard221_check1
    · exact energyShard221_check2
    · exact energyShard221_check3
  · intro c hc
    interval_cases c
    · exact energyShard222_check0
    · exact energyShard222_check1
    · exact energyShard222_check2
    · exact energyShard222_check3
  · intro c hc
    interval_cases c
    · exact energyShard223_check0
    · exact energyShard223_check1
    · exact energyShard223_check2
    · exact energyShard223_check3
  · intro c hc
    interval_cases c
    · exact energyShard224_check0
    · exact energyShard224_check1
    · exact energyShard224_check2
    · exact energyShard224_check3
  · intro c hc
    interval_cases c
    · exact energyShard225_check0
    · exact energyShard225_check1
    · exact energyShard225_check2
    · exact energyShard225_check3
  · intro c hc
    interval_cases c
    · exact energyShard226_check0
    · exact energyShard226_check1
    · exact energyShard226_check2
    · exact energyShard226_check3
  · intro c hc
    interval_cases c
    · exact energyShard227_check0
    · exact energyShard227_check1
    · exact energyShard227_check2
    · exact energyShard227_check3
  · intro c hc
    interval_cases c
    · exact energyShard228_check0
    · exact energyShard228_check1
    · exact energyShard228_check2
    · exact energyShard228_check3
  · intro c hc
    interval_cases c
    · exact energyShard229_check0
    · exact energyShard229_check1
    · exact energyShard229_check2
    · exact energyShard229_check3

end NavierStokes.Nonuniqueness.Shifted.Upper
