/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AngularRows
import Mathlib.Tactic.IntervalCases
import CAS.Numerics.Tactic

/-!
# The stored angular rows `0` to `49` of the family `6` of the odd fields

## Motivation

The literal `oddLam6` (`AngularRows.lean`) was computed when its module was elaborated. Are its
rows `0` to `49` the rows `oddAngRow 224 6 l` of the program?

## The idea

The kernel forms each row of the program and compares it with the stored row: one theorem a row,
so that the kernel never holds more than one row of the program.

## Main results

* `oddLam6_row000` to `oddLam6_row049` (one example each): one stored row is the row of the
  program.
* `oddLam6_rows00`: the same for every row `l` with `0 ≤ l < 50`.

## Relations

`oddAngRow` (`Exact/OddPrograms/AngularRowPrograms.lean`); the literals of `AngularRows.lean`.
Collected in `AngularRowsCheck.lean`. The twin of the even family is `November.opLamF_row`
(`ExactCert/OperatorRows/LamRows.lean`).

## What stays open

Nothing beyond the checks.

Written by `Computation/Exact/generate-odd-program-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open CAS.Numerics

/-- The stored row `0` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row000 :
    slotLookup (224 * 601) 0 8 oddLam6 0 = oddAngRow 224 6 0 := by
  cega

/-- The stored row `1` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row001 :
    slotLookup (224 * 601) 0 8 oddLam6 1 = oddAngRow 224 6 1 := by
  cega

/-- The stored row `2` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row002 :
    slotLookup (224 * 601) 0 8 oddLam6 2 = oddAngRow 224 6 2 := by
  cega

/-- The stored row `3` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row003 :
    slotLookup (224 * 601) 0 8 oddLam6 3 = oddAngRow 224 6 3 := by
  cega

/-- The stored row `4` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row004 :
    slotLookup (224 * 601) 0 8 oddLam6 4 = oddAngRow 224 6 4 := by
  cega

/-- The stored row `5` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row005 :
    slotLookup (224 * 601) 0 8 oddLam6 5 = oddAngRow 224 6 5 := by
  cega

/-- The stored row `6` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row006 :
    slotLookup (224 * 601) 0 8 oddLam6 6 = oddAngRow 224 6 6 := by
  cega

/-- The stored row `7` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row007 :
    slotLookup (224 * 601) 0 8 oddLam6 7 = oddAngRow 224 6 7 := by
  cega

/-- The stored row `8` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row008 :
    slotLookup (224 * 601) 0 8 oddLam6 8 = oddAngRow 224 6 8 := by
  cega

/-- The stored row `9` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row009 :
    slotLookup (224 * 601) 0 8 oddLam6 9 = oddAngRow 224 6 9 := by
  cega

/-- The stored row `10` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row010 :
    slotLookup (224 * 601) 0 8 oddLam6 10 = oddAngRow 224 6 10 := by
  cega

/-- The stored row `11` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row011 :
    slotLookup (224 * 601) 0 8 oddLam6 11 = oddAngRow 224 6 11 := by
  cega

/-- The stored row `12` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row012 :
    slotLookup (224 * 601) 0 8 oddLam6 12 = oddAngRow 224 6 12 := by
  cega

/-- The stored row `13` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row013 :
    slotLookup (224 * 601) 0 8 oddLam6 13 = oddAngRow 224 6 13 := by
  cega

/-- The stored row `14` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row014 :
    slotLookup (224 * 601) 0 8 oddLam6 14 = oddAngRow 224 6 14 := by
  cega

/-- The stored row `15` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row015 :
    slotLookup (224 * 601) 0 8 oddLam6 15 = oddAngRow 224 6 15 := by
  cega

/-- The stored row `16` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row016 :
    slotLookup (224 * 601) 0 8 oddLam6 16 = oddAngRow 224 6 16 := by
  cega

/-- The stored row `17` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row017 :
    slotLookup (224 * 601) 0 8 oddLam6 17 = oddAngRow 224 6 17 := by
  cega

/-- The stored row `18` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row018 :
    slotLookup (224 * 601) 0 8 oddLam6 18 = oddAngRow 224 6 18 := by
  cega

/-- The stored row `19` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row019 :
    slotLookup (224 * 601) 0 8 oddLam6 19 = oddAngRow 224 6 19 := by
  cega

/-- The stored row `20` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row020 :
    slotLookup (224 * 601) 0 8 oddLam6 20 = oddAngRow 224 6 20 := by
  cega

/-- The stored row `21` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row021 :
    slotLookup (224 * 601) 0 8 oddLam6 21 = oddAngRow 224 6 21 := by
  cega

/-- The stored row `22` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row022 :
    slotLookup (224 * 601) 0 8 oddLam6 22 = oddAngRow 224 6 22 := by
  cega

/-- The stored row `23` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row023 :
    slotLookup (224 * 601) 0 8 oddLam6 23 = oddAngRow 224 6 23 := by
  cega

/-- The stored row `24` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row024 :
    slotLookup (224 * 601) 0 8 oddLam6 24 = oddAngRow 224 6 24 := by
  cega

/-- The stored row `25` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row025 :
    slotLookup (224 * 601) 0 8 oddLam6 25 = oddAngRow 224 6 25 := by
  cega

/-- The stored row `26` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row026 :
    slotLookup (224 * 601) 0 8 oddLam6 26 = oddAngRow 224 6 26 := by
  cega

/-- The stored row `27` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row027 :
    slotLookup (224 * 601) 0 8 oddLam6 27 = oddAngRow 224 6 27 := by
  cega

/-- The stored row `28` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row028 :
    slotLookup (224 * 601) 0 8 oddLam6 28 = oddAngRow 224 6 28 := by
  cega

/-- The stored row `29` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row029 :
    slotLookup (224 * 601) 0 8 oddLam6 29 = oddAngRow 224 6 29 := by
  cega

/-- The stored row `30` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row030 :
    slotLookup (224 * 601) 0 8 oddLam6 30 = oddAngRow 224 6 30 := by
  cega

/-- The stored row `31` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row031 :
    slotLookup (224 * 601) 0 8 oddLam6 31 = oddAngRow 224 6 31 := by
  cega

/-- The stored row `32` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row032 :
    slotLookup (224 * 601) 0 8 oddLam6 32 = oddAngRow 224 6 32 := by
  cega

/-- The stored row `33` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row033 :
    slotLookup (224 * 601) 0 8 oddLam6 33 = oddAngRow 224 6 33 := by
  cega

/-- The stored row `34` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row034 :
    slotLookup (224 * 601) 0 8 oddLam6 34 = oddAngRow 224 6 34 := by
  cega

/-- The stored row `35` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row035 :
    slotLookup (224 * 601) 0 8 oddLam6 35 = oddAngRow 224 6 35 := by
  cega

/-- The stored row `36` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row036 :
    slotLookup (224 * 601) 0 8 oddLam6 36 = oddAngRow 224 6 36 := by
  cega

/-- The stored row `37` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row037 :
    slotLookup (224 * 601) 0 8 oddLam6 37 = oddAngRow 224 6 37 := by
  cega

/-- The stored row `38` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row038 :
    slotLookup (224 * 601) 0 8 oddLam6 38 = oddAngRow 224 6 38 := by
  cega

/-- The stored row `39` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row039 :
    slotLookup (224 * 601) 0 8 oddLam6 39 = oddAngRow 224 6 39 := by
  cega

/-- The stored row `40` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row040 :
    slotLookup (224 * 601) 0 8 oddLam6 40 = oddAngRow 224 6 40 := by
  cega

/-- The stored row `41` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row041 :
    slotLookup (224 * 601) 0 8 oddLam6 41 = oddAngRow 224 6 41 := by
  cega

/-- The stored row `42` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row042 :
    slotLookup (224 * 601) 0 8 oddLam6 42 = oddAngRow 224 6 42 := by
  cega

/-- The stored row `43` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row043 :
    slotLookup (224 * 601) 0 8 oddLam6 43 = oddAngRow 224 6 43 := by
  cega

/-- The stored row `44` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row044 :
    slotLookup (224 * 601) 0 8 oddLam6 44 = oddAngRow 224 6 44 := by
  cega

/-- The stored row `45` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row045 :
    slotLookup (224 * 601) 0 8 oddLam6 45 = oddAngRow 224 6 45 := by
  cega

/-- The stored row `46` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row046 :
    slotLookup (224 * 601) 0 8 oddLam6 46 = oddAngRow 224 6 46 := by
  cega

/-- The stored row `47` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row047 :
    slotLookup (224 * 601) 0 8 oddLam6 47 = oddAngRow 224 6 47 := by
  cega

/-- The stored row `48` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row048 :
    slotLookup (224 * 601) 0 8 oddLam6 48 = oddAngRow 224 6 48 := by
  cega

/-- The stored row `49` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row049 :
    slotLookup (224 * 601) 0 8 oddLam6 49 = oddAngRow 224 6 49 := by
  cega

/-- The stored rows `0` to `49` of the family `6` of the odd fields are the rows of the program. -/
theorem oddLam6_rows00 {l : ℕ} (h0 : 0 ≤ l) (h1 : l < 50) :
    slotLookup (224 * 601) 0 8 oddLam6 l = oddAngRow 224 6 l := by
  interval_cases l
  exacts [oddLam6_row000, oddLam6_row001, oddLam6_row002, oddLam6_row003, oddLam6_row004,
    oddLam6_row005, oddLam6_row006, oddLam6_row007, oddLam6_row008, oddLam6_row009,
    oddLam6_row010, oddLam6_row011, oddLam6_row012, oddLam6_row013, oddLam6_row014,
    oddLam6_row015, oddLam6_row016, oddLam6_row017, oddLam6_row018, oddLam6_row019,
    oddLam6_row020, oddLam6_row021, oddLam6_row022, oddLam6_row023, oddLam6_row024,
    oddLam6_row025, oddLam6_row026, oddLam6_row027, oddLam6_row028, oddLam6_row029,
    oddLam6_row030, oddLam6_row031, oddLam6_row032, oddLam6_row033, oddLam6_row034,
    oddLam6_row035, oddLam6_row036, oddLam6_row037, oddLam6_row038, oddLam6_row039,
    oddLam6_row040, oddLam6_row041, oddLam6_row042, oddLam6_row043, oddLam6_row044,
    oddLam6_row045, oddLam6_row046, oddLam6_row047, oddLam6_row048, oddLam6_row049]

end NavierStokes.Nonuniqueness.Exact.OddPrograms
