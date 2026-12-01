/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.SumData
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.SumData

/-!
# The weighted column sums of the odd eigenvectors, and two bounds

## Motivation

Are the three stored weighted sums of each odd eigenvector the sums over the `1260` modes? Are the
scaled numerators short enough for two limbs, and the lower energies positive?

## The idea

Five finite tests on integers.

## Main results

All for one example.

* `oddSumIM_check`, `oddSumIA_check`, `oddSumIL_check`, `oddSumCt_le`, `oddSumElO_pos`.

## Relations

`absColumnSum` (`Capture/SumPrograms.lean`); the tables of `SumData.lean`. `Sums.lean` uses the
five.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-ball-capture.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball
open NavierStokes.Nonuniqueness.Exact.Ball.Capture NavierStokes.Nonuniqueness.Exact.Ball.Pairing

/-- The first weighted sums of the columns are the stored ones. -/
theorem oddSumIM_check : ∀ j : Fin 25,
    oddSumIM j.val = absColumnSum 1260 (fun a ↦ oddSumCn a j.val) oddSumW1 := by
  cega [fast, batch := 6]

/-- The second weighted sums of the columns are the stored ones. -/
theorem oddSumIA_check : ∀ j : Fin 25,
    oddSumIA j.val = absColumnSum 1260 (fun a ↦ oddSumCn a j.val) oddSumW2 := by
  cega [fast, batch := 6]

/-- The third weighted sums of the columns are the stored ones. -/
theorem oddSumIL_check : ∀ j : Fin 25,
    oddSumIL j.val = absColumnSum 1260 (fun a ↦ oddSumCn a j.val) fun a ↦ 2 ^ oddCapP a := by
  cega [fast, batch := 6]

/-- Every scaled numerator of the eigenvectors is at most `2 ^ 98` in absolute value, so its
two limbs are at most `2 ^ 49`. -/
theorem oddSumCt_le : ∀ l : Fin 1260,
    CAS.Numerics.natAll 25 (fun j ↦ Nat.ble (oddSumCt l.val j).natAbs (2 ^ 98)) = true := by
  cega [fast, batch := 64]

/-- The lower bounds of the energies are positive. -/
theorem oddSumElO_pos : ∀ k : Fin 1260, 0 < oddSumElO k.val := by
  cega [fast, batch := 128]

end NavierStokes.Nonuniqueness.Exact.November
