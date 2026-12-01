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
# The stored angular rows `0` to `49` of the family `5` of the odd fields

## Motivation

The literal `oddLam5` (`AngularRows.lean`) was computed when its module was elaborated. Are its
rows `0` to `49` the rows `oddAngRow 224 5 l` of the program?

## The idea

The kernel forms each row of the program and compares it with the stored row: one theorem a row,
so that the kernel never holds more than one row of the program.

## Main results

* `oddLam5_row000` to `oddLam5_row049` (one example each): one stored row is the row of the
  program.
* `oddLam5_rows00`: the same for every row `l` with `0 ≤ l < 50`.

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

/-- The stored row `0` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row000 :
    slotLookup (224 * 601) 0 8 oddLam5 0 = oddAngRow 224 5 0 := by
  cega

/-- The stored row `1` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row001 :
    slotLookup (224 * 601) 0 8 oddLam5 1 = oddAngRow 224 5 1 := by
  cega

/-- The stored row `2` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row002 :
    slotLookup (224 * 601) 0 8 oddLam5 2 = oddAngRow 224 5 2 := by
  cega

/-- The stored row `3` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row003 :
    slotLookup (224 * 601) 0 8 oddLam5 3 = oddAngRow 224 5 3 := by
  cega

/-- The stored row `4` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row004 :
    slotLookup (224 * 601) 0 8 oddLam5 4 = oddAngRow 224 5 4 := by
  cega

/-- The stored row `5` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row005 :
    slotLookup (224 * 601) 0 8 oddLam5 5 = oddAngRow 224 5 5 := by
  cega

/-- The stored row `6` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row006 :
    slotLookup (224 * 601) 0 8 oddLam5 6 = oddAngRow 224 5 6 := by
  cega

/-- The stored row `7` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row007 :
    slotLookup (224 * 601) 0 8 oddLam5 7 = oddAngRow 224 5 7 := by
  cega

/-- The stored row `8` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row008 :
    slotLookup (224 * 601) 0 8 oddLam5 8 = oddAngRow 224 5 8 := by
  cega

/-- The stored row `9` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row009 :
    slotLookup (224 * 601) 0 8 oddLam5 9 = oddAngRow 224 5 9 := by
  cega

/-- The stored row `10` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row010 :
    slotLookup (224 * 601) 0 8 oddLam5 10 = oddAngRow 224 5 10 := by
  cega

/-- The stored row `11` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row011 :
    slotLookup (224 * 601) 0 8 oddLam5 11 = oddAngRow 224 5 11 := by
  cega

/-- The stored row `12` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row012 :
    slotLookup (224 * 601) 0 8 oddLam5 12 = oddAngRow 224 5 12 := by
  cega

/-- The stored row `13` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row013 :
    slotLookup (224 * 601) 0 8 oddLam5 13 = oddAngRow 224 5 13 := by
  cega

/-- The stored row `14` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row014 :
    slotLookup (224 * 601) 0 8 oddLam5 14 = oddAngRow 224 5 14 := by
  cega

/-- The stored row `15` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row015 :
    slotLookup (224 * 601) 0 8 oddLam5 15 = oddAngRow 224 5 15 := by
  cega

/-- The stored row `16` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row016 :
    slotLookup (224 * 601) 0 8 oddLam5 16 = oddAngRow 224 5 16 := by
  cega

/-- The stored row `17` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row017 :
    slotLookup (224 * 601) 0 8 oddLam5 17 = oddAngRow 224 5 17 := by
  cega

/-- The stored row `18` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row018 :
    slotLookup (224 * 601) 0 8 oddLam5 18 = oddAngRow 224 5 18 := by
  cega

/-- The stored row `19` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row019 :
    slotLookup (224 * 601) 0 8 oddLam5 19 = oddAngRow 224 5 19 := by
  cega

/-- The stored row `20` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row020 :
    slotLookup (224 * 601) 0 8 oddLam5 20 = oddAngRow 224 5 20 := by
  cega

/-- The stored row `21` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row021 :
    slotLookup (224 * 601) 0 8 oddLam5 21 = oddAngRow 224 5 21 := by
  cega

/-- The stored row `22` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row022 :
    slotLookup (224 * 601) 0 8 oddLam5 22 = oddAngRow 224 5 22 := by
  cega

/-- The stored row `23` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row023 :
    slotLookup (224 * 601) 0 8 oddLam5 23 = oddAngRow 224 5 23 := by
  cega

/-- The stored row `24` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row024 :
    slotLookup (224 * 601) 0 8 oddLam5 24 = oddAngRow 224 5 24 := by
  cega

/-- The stored row `25` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row025 :
    slotLookup (224 * 601) 0 8 oddLam5 25 = oddAngRow 224 5 25 := by
  cega

/-- The stored row `26` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row026 :
    slotLookup (224 * 601) 0 8 oddLam5 26 = oddAngRow 224 5 26 := by
  cega

/-- The stored row `27` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row027 :
    slotLookup (224 * 601) 0 8 oddLam5 27 = oddAngRow 224 5 27 := by
  cega

/-- The stored row `28` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row028 :
    slotLookup (224 * 601) 0 8 oddLam5 28 = oddAngRow 224 5 28 := by
  cega

/-- The stored row `29` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row029 :
    slotLookup (224 * 601) 0 8 oddLam5 29 = oddAngRow 224 5 29 := by
  cega

/-- The stored row `30` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row030 :
    slotLookup (224 * 601) 0 8 oddLam5 30 = oddAngRow 224 5 30 := by
  cega

/-- The stored row `31` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row031 :
    slotLookup (224 * 601) 0 8 oddLam5 31 = oddAngRow 224 5 31 := by
  cega

/-- The stored row `32` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row032 :
    slotLookup (224 * 601) 0 8 oddLam5 32 = oddAngRow 224 5 32 := by
  cega

/-- The stored row `33` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row033 :
    slotLookup (224 * 601) 0 8 oddLam5 33 = oddAngRow 224 5 33 := by
  cega

/-- The stored row `34` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row034 :
    slotLookup (224 * 601) 0 8 oddLam5 34 = oddAngRow 224 5 34 := by
  cega

/-- The stored row `35` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row035 :
    slotLookup (224 * 601) 0 8 oddLam5 35 = oddAngRow 224 5 35 := by
  cega

/-- The stored row `36` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row036 :
    slotLookup (224 * 601) 0 8 oddLam5 36 = oddAngRow 224 5 36 := by
  cega

/-- The stored row `37` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row037 :
    slotLookup (224 * 601) 0 8 oddLam5 37 = oddAngRow 224 5 37 := by
  cega

/-- The stored row `38` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row038 :
    slotLookup (224 * 601) 0 8 oddLam5 38 = oddAngRow 224 5 38 := by
  cega

/-- The stored row `39` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row039 :
    slotLookup (224 * 601) 0 8 oddLam5 39 = oddAngRow 224 5 39 := by
  cega

/-- The stored row `40` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row040 :
    slotLookup (224 * 601) 0 8 oddLam5 40 = oddAngRow 224 5 40 := by
  cega

/-- The stored row `41` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row041 :
    slotLookup (224 * 601) 0 8 oddLam5 41 = oddAngRow 224 5 41 := by
  cega

/-- The stored row `42` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row042 :
    slotLookup (224 * 601) 0 8 oddLam5 42 = oddAngRow 224 5 42 := by
  cega

/-- The stored row `43` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row043 :
    slotLookup (224 * 601) 0 8 oddLam5 43 = oddAngRow 224 5 43 := by
  cega

/-- The stored row `44` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row044 :
    slotLookup (224 * 601) 0 8 oddLam5 44 = oddAngRow 224 5 44 := by
  cega

/-- The stored row `45` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row045 :
    slotLookup (224 * 601) 0 8 oddLam5 45 = oddAngRow 224 5 45 := by
  cega

/-- The stored row `46` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row046 :
    slotLookup (224 * 601) 0 8 oddLam5 46 = oddAngRow 224 5 46 := by
  cega

/-- The stored row `47` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row047 :
    slotLookup (224 * 601) 0 8 oddLam5 47 = oddAngRow 224 5 47 := by
  cega

/-- The stored row `48` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row048 :
    slotLookup (224 * 601) 0 8 oddLam5 48 = oddAngRow 224 5 48 := by
  cega

/-- The stored row `49` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row049 :
    slotLookup (224 * 601) 0 8 oddLam5 49 = oddAngRow 224 5 49 := by
  cega

/-- The stored rows `0` to `49` of the family `5` of the odd fields are the rows of the program. -/
theorem oddLam5_rows00 {l : ℕ} (h0 : 0 ≤ l) (h1 : l < 50) :
    slotLookup (224 * 601) 0 8 oddLam5 l = oddAngRow 224 5 l := by
  interval_cases l
  exacts [oddLam5_row000, oddLam5_row001, oddLam5_row002, oddLam5_row003, oddLam5_row004,
    oddLam5_row005, oddLam5_row006, oddLam5_row007, oddLam5_row008, oddLam5_row009,
    oddLam5_row010, oddLam5_row011, oddLam5_row012, oddLam5_row013, oddLam5_row014,
    oddLam5_row015, oddLam5_row016, oddLam5_row017, oddLam5_row018, oddLam5_row019,
    oddLam5_row020, oddLam5_row021, oddLam5_row022, oddLam5_row023, oddLam5_row024,
    oddLam5_row025, oddLam5_row026, oddLam5_row027, oddLam5_row028, oddLam5_row029,
    oddLam5_row030, oddLam5_row031, oddLam5_row032, oddLam5_row033, oddLam5_row034,
    oddLam5_row035, oddLam5_row036, oddLam5_row037, oddLam5_row038, oddLam5_row039,
    oddLam5_row040, oddLam5_row041, oddLam5_row042, oddLam5_row043, oddLam5_row044,
    oddLam5_row045, oddLam5_row046, oddLam5_row047, oddLam5_row048, oddLam5_row049]

end NavierStokes.Nonuniqueness.Exact.OddPrograms
