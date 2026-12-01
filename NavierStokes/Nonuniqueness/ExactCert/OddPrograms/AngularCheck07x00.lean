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
# The stored angular rows `0` to `49` of the family `7` of the odd fields

## Motivation

The literal `oddLam7` (`AngularRows.lean`) was computed when its module was elaborated. Are its
rows `0` to `49` the rows `oddAngRow 224 7 l` of the program?

## The idea

The kernel forms each row of the program and compares it with the stored row: one theorem a row,
so that the kernel never holds more than one row of the program.

## Main results

* `oddLam7_row000` to `oddLam7_row049` (one example each): one stored row is the row of the
  program.
* `oddLam7_rows00`: the same for every row `l` with `0 ≤ l < 50`.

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

/-- The stored row `0` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row000 :
    slotLookup (224 * 601) 0 8 oddLam7 0 = oddAngRow 224 7 0 := by
  cega

/-- The stored row `1` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row001 :
    slotLookup (224 * 601) 0 8 oddLam7 1 = oddAngRow 224 7 1 := by
  cega

/-- The stored row `2` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row002 :
    slotLookup (224 * 601) 0 8 oddLam7 2 = oddAngRow 224 7 2 := by
  cega

/-- The stored row `3` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row003 :
    slotLookup (224 * 601) 0 8 oddLam7 3 = oddAngRow 224 7 3 := by
  cega

/-- The stored row `4` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row004 :
    slotLookup (224 * 601) 0 8 oddLam7 4 = oddAngRow 224 7 4 := by
  cega

/-- The stored row `5` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row005 :
    slotLookup (224 * 601) 0 8 oddLam7 5 = oddAngRow 224 7 5 := by
  cega

/-- The stored row `6` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row006 :
    slotLookup (224 * 601) 0 8 oddLam7 6 = oddAngRow 224 7 6 := by
  cega

/-- The stored row `7` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row007 :
    slotLookup (224 * 601) 0 8 oddLam7 7 = oddAngRow 224 7 7 := by
  cega

/-- The stored row `8` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row008 :
    slotLookup (224 * 601) 0 8 oddLam7 8 = oddAngRow 224 7 8 := by
  cega

/-- The stored row `9` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row009 :
    slotLookup (224 * 601) 0 8 oddLam7 9 = oddAngRow 224 7 9 := by
  cega

/-- The stored row `10` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row010 :
    slotLookup (224 * 601) 0 8 oddLam7 10 = oddAngRow 224 7 10 := by
  cega

/-- The stored row `11` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row011 :
    slotLookup (224 * 601) 0 8 oddLam7 11 = oddAngRow 224 7 11 := by
  cega

/-- The stored row `12` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row012 :
    slotLookup (224 * 601) 0 8 oddLam7 12 = oddAngRow 224 7 12 := by
  cega

/-- The stored row `13` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row013 :
    slotLookup (224 * 601) 0 8 oddLam7 13 = oddAngRow 224 7 13 := by
  cega

/-- The stored row `14` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row014 :
    slotLookup (224 * 601) 0 8 oddLam7 14 = oddAngRow 224 7 14 := by
  cega

/-- The stored row `15` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row015 :
    slotLookup (224 * 601) 0 8 oddLam7 15 = oddAngRow 224 7 15 := by
  cega

/-- The stored row `16` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row016 :
    slotLookup (224 * 601) 0 8 oddLam7 16 = oddAngRow 224 7 16 := by
  cega

/-- The stored row `17` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row017 :
    slotLookup (224 * 601) 0 8 oddLam7 17 = oddAngRow 224 7 17 := by
  cega

/-- The stored row `18` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row018 :
    slotLookup (224 * 601) 0 8 oddLam7 18 = oddAngRow 224 7 18 := by
  cega

/-- The stored row `19` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row019 :
    slotLookup (224 * 601) 0 8 oddLam7 19 = oddAngRow 224 7 19 := by
  cega

/-- The stored row `20` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row020 :
    slotLookup (224 * 601) 0 8 oddLam7 20 = oddAngRow 224 7 20 := by
  cega

/-- The stored row `21` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row021 :
    slotLookup (224 * 601) 0 8 oddLam7 21 = oddAngRow 224 7 21 := by
  cega

/-- The stored row `22` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row022 :
    slotLookup (224 * 601) 0 8 oddLam7 22 = oddAngRow 224 7 22 := by
  cega

/-- The stored row `23` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row023 :
    slotLookup (224 * 601) 0 8 oddLam7 23 = oddAngRow 224 7 23 := by
  cega

/-- The stored row `24` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row024 :
    slotLookup (224 * 601) 0 8 oddLam7 24 = oddAngRow 224 7 24 := by
  cega

/-- The stored row `25` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row025 :
    slotLookup (224 * 601) 0 8 oddLam7 25 = oddAngRow 224 7 25 := by
  cega

/-- The stored row `26` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row026 :
    slotLookup (224 * 601) 0 8 oddLam7 26 = oddAngRow 224 7 26 := by
  cega

/-- The stored row `27` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row027 :
    slotLookup (224 * 601) 0 8 oddLam7 27 = oddAngRow 224 7 27 := by
  cega

/-- The stored row `28` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row028 :
    slotLookup (224 * 601) 0 8 oddLam7 28 = oddAngRow 224 7 28 := by
  cega

/-- The stored row `29` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row029 :
    slotLookup (224 * 601) 0 8 oddLam7 29 = oddAngRow 224 7 29 := by
  cega

/-- The stored row `30` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row030 :
    slotLookup (224 * 601) 0 8 oddLam7 30 = oddAngRow 224 7 30 := by
  cega

/-- The stored row `31` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row031 :
    slotLookup (224 * 601) 0 8 oddLam7 31 = oddAngRow 224 7 31 := by
  cega

/-- The stored row `32` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row032 :
    slotLookup (224 * 601) 0 8 oddLam7 32 = oddAngRow 224 7 32 := by
  cega

/-- The stored row `33` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row033 :
    slotLookup (224 * 601) 0 8 oddLam7 33 = oddAngRow 224 7 33 := by
  cega

/-- The stored row `34` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row034 :
    slotLookup (224 * 601) 0 8 oddLam7 34 = oddAngRow 224 7 34 := by
  cega

/-- The stored row `35` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row035 :
    slotLookup (224 * 601) 0 8 oddLam7 35 = oddAngRow 224 7 35 := by
  cega

/-- The stored row `36` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row036 :
    slotLookup (224 * 601) 0 8 oddLam7 36 = oddAngRow 224 7 36 := by
  cega

/-- The stored row `37` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row037 :
    slotLookup (224 * 601) 0 8 oddLam7 37 = oddAngRow 224 7 37 := by
  cega

/-- The stored row `38` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row038 :
    slotLookup (224 * 601) 0 8 oddLam7 38 = oddAngRow 224 7 38 := by
  cega

/-- The stored row `39` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row039 :
    slotLookup (224 * 601) 0 8 oddLam7 39 = oddAngRow 224 7 39 := by
  cega

/-- The stored row `40` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row040 :
    slotLookup (224 * 601) 0 8 oddLam7 40 = oddAngRow 224 7 40 := by
  cega

/-- The stored row `41` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row041 :
    slotLookup (224 * 601) 0 8 oddLam7 41 = oddAngRow 224 7 41 := by
  cega

/-- The stored row `42` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row042 :
    slotLookup (224 * 601) 0 8 oddLam7 42 = oddAngRow 224 7 42 := by
  cega

/-- The stored row `43` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row043 :
    slotLookup (224 * 601) 0 8 oddLam7 43 = oddAngRow 224 7 43 := by
  cega

/-- The stored row `44` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row044 :
    slotLookup (224 * 601) 0 8 oddLam7 44 = oddAngRow 224 7 44 := by
  cega

/-- The stored row `45` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row045 :
    slotLookup (224 * 601) 0 8 oddLam7 45 = oddAngRow 224 7 45 := by
  cega

/-- The stored row `46` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row046 :
    slotLookup (224 * 601) 0 8 oddLam7 46 = oddAngRow 224 7 46 := by
  cega

/-- The stored row `47` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row047 :
    slotLookup (224 * 601) 0 8 oddLam7 47 = oddAngRow 224 7 47 := by
  cega

/-- The stored row `48` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row048 :
    slotLookup (224 * 601) 0 8 oddLam7 48 = oddAngRow 224 7 48 := by
  cega

/-- The stored row `49` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row049 :
    slotLookup (224 * 601) 0 8 oddLam7 49 = oddAngRow 224 7 49 := by
  cega

/-- The stored rows `0` to `49` of the family `7` of the odd fields are the rows of the program. -/
theorem oddLam7_rows00 {l : ℕ} (h0 : 0 ≤ l) (h1 : l < 50) :
    slotLookup (224 * 601) 0 8 oddLam7 l = oddAngRow 224 7 l := by
  interval_cases l
  exacts [oddLam7_row000, oddLam7_row001, oddLam7_row002, oddLam7_row003, oddLam7_row004,
    oddLam7_row005, oddLam7_row006, oddLam7_row007, oddLam7_row008, oddLam7_row009,
    oddLam7_row010, oddLam7_row011, oddLam7_row012, oddLam7_row013, oddLam7_row014,
    oddLam7_row015, oddLam7_row016, oddLam7_row017, oddLam7_row018, oddLam7_row019,
    oddLam7_row020, oddLam7_row021, oddLam7_row022, oddLam7_row023, oddLam7_row024,
    oddLam7_row025, oddLam7_row026, oddLam7_row027, oddLam7_row028, oddLam7_row029,
    oddLam7_row030, oddLam7_row031, oddLam7_row032, oddLam7_row033, oddLam7_row034,
    oddLam7_row035, oddLam7_row036, oddLam7_row037, oddLam7_row038, oddLam7_row039,
    oddLam7_row040, oddLam7_row041, oddLam7_row042, oddLam7_row043, oddLam7_row044,
    oddLam7_row045, oddLam7_row046, oddLam7_row047, oddLam7_row048, oddLam7_row049]

end NavierStokes.Nonuniqueness.Exact.OddPrograms
