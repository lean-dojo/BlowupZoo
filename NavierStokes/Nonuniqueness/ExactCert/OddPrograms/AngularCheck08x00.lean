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
# The stored angular rows `0` to `49` of the family `8` of the odd fields

## Motivation

The literal `oddLam8` (`AngularRows.lean`) was computed when its module was elaborated. Are its
rows `0` to `49` the rows `oddAngRow 224 8 l` of the program?

## The idea

The kernel forms each row of the program and compares it with the stored row: one theorem a row,
so that the kernel never holds more than one row of the program.

## Main results

* `oddLam8_row000` to `oddLam8_row049` (one example each): one stored row is the row of the
  program.
* `oddLam8_rows00`: the same for every row `l` with `0 ≤ l < 50`.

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

/-- The stored row `0` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row000 :
    slotLookup (224 * 601) 0 8 oddLam8 0 = oddAngRow 224 8 0 := by
  cega

/-- The stored row `1` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row001 :
    slotLookup (224 * 601) 0 8 oddLam8 1 = oddAngRow 224 8 1 := by
  cega

/-- The stored row `2` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row002 :
    slotLookup (224 * 601) 0 8 oddLam8 2 = oddAngRow 224 8 2 := by
  cega

/-- The stored row `3` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row003 :
    slotLookup (224 * 601) 0 8 oddLam8 3 = oddAngRow 224 8 3 := by
  cega

/-- The stored row `4` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row004 :
    slotLookup (224 * 601) 0 8 oddLam8 4 = oddAngRow 224 8 4 := by
  cega

/-- The stored row `5` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row005 :
    slotLookup (224 * 601) 0 8 oddLam8 5 = oddAngRow 224 8 5 := by
  cega

/-- The stored row `6` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row006 :
    slotLookup (224 * 601) 0 8 oddLam8 6 = oddAngRow 224 8 6 := by
  cega

/-- The stored row `7` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row007 :
    slotLookup (224 * 601) 0 8 oddLam8 7 = oddAngRow 224 8 7 := by
  cega

/-- The stored row `8` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row008 :
    slotLookup (224 * 601) 0 8 oddLam8 8 = oddAngRow 224 8 8 := by
  cega

/-- The stored row `9` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row009 :
    slotLookup (224 * 601) 0 8 oddLam8 9 = oddAngRow 224 8 9 := by
  cega

/-- The stored row `10` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row010 :
    slotLookup (224 * 601) 0 8 oddLam8 10 = oddAngRow 224 8 10 := by
  cega

/-- The stored row `11` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row011 :
    slotLookup (224 * 601) 0 8 oddLam8 11 = oddAngRow 224 8 11 := by
  cega

/-- The stored row `12` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row012 :
    slotLookup (224 * 601) 0 8 oddLam8 12 = oddAngRow 224 8 12 := by
  cega

/-- The stored row `13` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row013 :
    slotLookup (224 * 601) 0 8 oddLam8 13 = oddAngRow 224 8 13 := by
  cega

/-- The stored row `14` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row014 :
    slotLookup (224 * 601) 0 8 oddLam8 14 = oddAngRow 224 8 14 := by
  cega

/-- The stored row `15` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row015 :
    slotLookup (224 * 601) 0 8 oddLam8 15 = oddAngRow 224 8 15 := by
  cega

/-- The stored row `16` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row016 :
    slotLookup (224 * 601) 0 8 oddLam8 16 = oddAngRow 224 8 16 := by
  cega

/-- The stored row `17` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row017 :
    slotLookup (224 * 601) 0 8 oddLam8 17 = oddAngRow 224 8 17 := by
  cega

/-- The stored row `18` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row018 :
    slotLookup (224 * 601) 0 8 oddLam8 18 = oddAngRow 224 8 18 := by
  cega

/-- The stored row `19` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row019 :
    slotLookup (224 * 601) 0 8 oddLam8 19 = oddAngRow 224 8 19 := by
  cega

/-- The stored row `20` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row020 :
    slotLookup (224 * 601) 0 8 oddLam8 20 = oddAngRow 224 8 20 := by
  cega

/-- The stored row `21` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row021 :
    slotLookup (224 * 601) 0 8 oddLam8 21 = oddAngRow 224 8 21 := by
  cega

/-- The stored row `22` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row022 :
    slotLookup (224 * 601) 0 8 oddLam8 22 = oddAngRow 224 8 22 := by
  cega

/-- The stored row `23` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row023 :
    slotLookup (224 * 601) 0 8 oddLam8 23 = oddAngRow 224 8 23 := by
  cega

/-- The stored row `24` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row024 :
    slotLookup (224 * 601) 0 8 oddLam8 24 = oddAngRow 224 8 24 := by
  cega

/-- The stored row `25` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row025 :
    slotLookup (224 * 601) 0 8 oddLam8 25 = oddAngRow 224 8 25 := by
  cega

/-- The stored row `26` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row026 :
    slotLookup (224 * 601) 0 8 oddLam8 26 = oddAngRow 224 8 26 := by
  cega

/-- The stored row `27` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row027 :
    slotLookup (224 * 601) 0 8 oddLam8 27 = oddAngRow 224 8 27 := by
  cega

/-- The stored row `28` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row028 :
    slotLookup (224 * 601) 0 8 oddLam8 28 = oddAngRow 224 8 28 := by
  cega

/-- The stored row `29` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row029 :
    slotLookup (224 * 601) 0 8 oddLam8 29 = oddAngRow 224 8 29 := by
  cega

/-- The stored row `30` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row030 :
    slotLookup (224 * 601) 0 8 oddLam8 30 = oddAngRow 224 8 30 := by
  cega

/-- The stored row `31` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row031 :
    slotLookup (224 * 601) 0 8 oddLam8 31 = oddAngRow 224 8 31 := by
  cega

/-- The stored row `32` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row032 :
    slotLookup (224 * 601) 0 8 oddLam8 32 = oddAngRow 224 8 32 := by
  cega

/-- The stored row `33` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row033 :
    slotLookup (224 * 601) 0 8 oddLam8 33 = oddAngRow 224 8 33 := by
  cega

/-- The stored row `34` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row034 :
    slotLookup (224 * 601) 0 8 oddLam8 34 = oddAngRow 224 8 34 := by
  cega

/-- The stored row `35` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row035 :
    slotLookup (224 * 601) 0 8 oddLam8 35 = oddAngRow 224 8 35 := by
  cega

/-- The stored row `36` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row036 :
    slotLookup (224 * 601) 0 8 oddLam8 36 = oddAngRow 224 8 36 := by
  cega

/-- The stored row `37` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row037 :
    slotLookup (224 * 601) 0 8 oddLam8 37 = oddAngRow 224 8 37 := by
  cega

/-- The stored row `38` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row038 :
    slotLookup (224 * 601) 0 8 oddLam8 38 = oddAngRow 224 8 38 := by
  cega

/-- The stored row `39` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row039 :
    slotLookup (224 * 601) 0 8 oddLam8 39 = oddAngRow 224 8 39 := by
  cega

/-- The stored row `40` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row040 :
    slotLookup (224 * 601) 0 8 oddLam8 40 = oddAngRow 224 8 40 := by
  cega

/-- The stored row `41` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row041 :
    slotLookup (224 * 601) 0 8 oddLam8 41 = oddAngRow 224 8 41 := by
  cega

/-- The stored row `42` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row042 :
    slotLookup (224 * 601) 0 8 oddLam8 42 = oddAngRow 224 8 42 := by
  cega

/-- The stored row `43` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row043 :
    slotLookup (224 * 601) 0 8 oddLam8 43 = oddAngRow 224 8 43 := by
  cega

/-- The stored row `44` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row044 :
    slotLookup (224 * 601) 0 8 oddLam8 44 = oddAngRow 224 8 44 := by
  cega

/-- The stored row `45` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row045 :
    slotLookup (224 * 601) 0 8 oddLam8 45 = oddAngRow 224 8 45 := by
  cega

/-- The stored row `46` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row046 :
    slotLookup (224 * 601) 0 8 oddLam8 46 = oddAngRow 224 8 46 := by
  cega

/-- The stored row `47` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row047 :
    slotLookup (224 * 601) 0 8 oddLam8 47 = oddAngRow 224 8 47 := by
  cega

/-- The stored row `48` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row048 :
    slotLookup (224 * 601) 0 8 oddLam8 48 = oddAngRow 224 8 48 := by
  cega

/-- The stored row `49` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row049 :
    slotLookup (224 * 601) 0 8 oddLam8 49 = oddAngRow 224 8 49 := by
  cega

/-- The stored rows `0` to `49` of the family `8` of the odd fields are the rows of the program. -/
theorem oddLam8_rows00 {l : ℕ} (h0 : 0 ≤ l) (h1 : l < 50) :
    slotLookup (224 * 601) 0 8 oddLam8 l = oddAngRow 224 8 l := by
  interval_cases l
  exacts [oddLam8_row000, oddLam8_row001, oddLam8_row002, oddLam8_row003, oddLam8_row004,
    oddLam8_row005, oddLam8_row006, oddLam8_row007, oddLam8_row008, oddLam8_row009,
    oddLam8_row010, oddLam8_row011, oddLam8_row012, oddLam8_row013, oddLam8_row014,
    oddLam8_row015, oddLam8_row016, oddLam8_row017, oddLam8_row018, oddLam8_row019,
    oddLam8_row020, oddLam8_row021, oddLam8_row022, oddLam8_row023, oddLam8_row024,
    oddLam8_row025, oddLam8_row026, oddLam8_row027, oddLam8_row028, oddLam8_row029,
    oddLam8_row030, oddLam8_row031, oddLam8_row032, oddLam8_row033, oddLam8_row034,
    oddLam8_row035, oddLam8_row036, oddLam8_row037, oddLam8_row038, oddLam8_row039,
    oddLam8_row040, oddLam8_row041, oddLam8_row042, oddLam8_row043, oddLam8_row044,
    oddLam8_row045, oddLam8_row046, oddLam8_row047, oddLam8_row048, oddLam8_row049]

end NavierStokes.Nonuniqueness.Exact.OddPrograms
