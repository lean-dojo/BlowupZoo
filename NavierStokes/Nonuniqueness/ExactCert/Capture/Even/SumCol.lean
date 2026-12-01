/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.SumData
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.SumData

/-!
# The weighted column sums of the even eigenvectors, and two bounds

## Motivation

Are the three stored weighted sums of each even eigenvector the sums over the `1257` modes? Are
the scaled numerators short enough for two limbs, and the lower energies positive?

## The idea

Five finite tests on integers.

## Main results

All for one example.

* `evenSumIM_check`, `evenSumIA_check`, `evenSumIL_check`, `evenSumCt_le`, `evenSumElO_pos`.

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
theorem evenSumIM_check : ∀ j : Fin 18,
    evenSumIM j.val = absColumnSum 1257 (fun a ↦ evenSumCn a j.val) evenSumW1 := by
  cega [fast, batch := 6]

/-- The second weighted sums of the columns are the stored ones. -/
theorem evenSumIA_check : ∀ j : Fin 18,
    evenSumIA j.val = absColumnSum 1257 (fun a ↦ evenSumCn a j.val) evenSumW2 := by
  cega [fast, batch := 6]

/-- The third weighted sums of the columns are the stored ones. -/
theorem evenSumIL_check : ∀ j : Fin 18,
    evenSumIL j.val = absColumnSum 1257 (fun a ↦ evenSumCn a j.val) fun a ↦ 2 ^ evenCapP a := by
  cega [fast, batch := 6]

/-- Every scaled numerator of the eigenvectors is at most `2 ^ 100` in absolute value, so its
two limbs are at most `2 ^ 50`. -/
theorem evenSumCt_le : ∀ l : Fin 1257,
    CAS.Numerics.natAll 18 (fun j ↦ Nat.ble (evenSumCt l.val j).natAbs (2 ^ 100)) = true := by
  cega [fast, batch := 64]

/-- The lower bounds of the energies are positive. -/
theorem evenSumElO_pos : ∀ k : Fin 1257, 0 < evenSumElO k.val := by
  cega [fast, batch := 128]

end NavierStokes.Nonuniqueness.Exact.November
