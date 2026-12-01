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
# The stored angular rows `0` to `49` of the family `11` of the odd fields

## Motivation

The literal `oddLam11` (`AngularRows.lean`) was computed when its module was elaborated. Are its
rows `0` to `49` the rows `oddAngRow 224 11 l` of the program?

## The idea

The kernel forms each row of the program and compares it with the stored row: one theorem a row,
so that the kernel never holds more than one row of the program.

## Main results

* `oddLam11_row000` to `oddLam11_row049` (one example each): one stored row is the row of the
  program.
* `oddLam11_rows00`: the same for every row `l` with `0 ≤ l < 50`.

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

/-- The stored row `0` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row000 :
    slotLookup (224 * 601) 0 8 oddLam11 0 = oddAngRow 224 11 0 := by
  cega

/-- The stored row `1` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row001 :
    slotLookup (224 * 601) 0 8 oddLam11 1 = oddAngRow 224 11 1 := by
  cega

/-- The stored row `2` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row002 :
    slotLookup (224 * 601) 0 8 oddLam11 2 = oddAngRow 224 11 2 := by
  cega

/-- The stored row `3` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row003 :
    slotLookup (224 * 601) 0 8 oddLam11 3 = oddAngRow 224 11 3 := by
  cega

/-- The stored row `4` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row004 :
    slotLookup (224 * 601) 0 8 oddLam11 4 = oddAngRow 224 11 4 := by
  cega

/-- The stored row `5` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row005 :
    slotLookup (224 * 601) 0 8 oddLam11 5 = oddAngRow 224 11 5 := by
  cega

/-- The stored row `6` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row006 :
    slotLookup (224 * 601) 0 8 oddLam11 6 = oddAngRow 224 11 6 := by
  cega

/-- The stored row `7` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row007 :
    slotLookup (224 * 601) 0 8 oddLam11 7 = oddAngRow 224 11 7 := by
  cega

/-- The stored row `8` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row008 :
    slotLookup (224 * 601) 0 8 oddLam11 8 = oddAngRow 224 11 8 := by
  cega

/-- The stored row `9` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row009 :
    slotLookup (224 * 601) 0 8 oddLam11 9 = oddAngRow 224 11 9 := by
  cega

/-- The stored row `10` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row010 :
    slotLookup (224 * 601) 0 8 oddLam11 10 = oddAngRow 224 11 10 := by
  cega

/-- The stored row `11` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row011 :
    slotLookup (224 * 601) 0 8 oddLam11 11 = oddAngRow 224 11 11 := by
  cega

/-- The stored row `12` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row012 :
    slotLookup (224 * 601) 0 8 oddLam11 12 = oddAngRow 224 11 12 := by
  cega

/-- The stored row `13` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row013 :
    slotLookup (224 * 601) 0 8 oddLam11 13 = oddAngRow 224 11 13 := by
  cega

/-- The stored row `14` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row014 :
    slotLookup (224 * 601) 0 8 oddLam11 14 = oddAngRow 224 11 14 := by
  cega

/-- The stored row `15` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row015 :
    slotLookup (224 * 601) 0 8 oddLam11 15 = oddAngRow 224 11 15 := by
  cega

/-- The stored row `16` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row016 :
    slotLookup (224 * 601) 0 8 oddLam11 16 = oddAngRow 224 11 16 := by
  cega

/-- The stored row `17` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row017 :
    slotLookup (224 * 601) 0 8 oddLam11 17 = oddAngRow 224 11 17 := by
  cega

/-- The stored row `18` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row018 :
    slotLookup (224 * 601) 0 8 oddLam11 18 = oddAngRow 224 11 18 := by
  cega

/-- The stored row `19` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row019 :
    slotLookup (224 * 601) 0 8 oddLam11 19 = oddAngRow 224 11 19 := by
  cega

/-- The stored row `20` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row020 :
    slotLookup (224 * 601) 0 8 oddLam11 20 = oddAngRow 224 11 20 := by
  cega

/-- The stored row `21` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row021 :
    slotLookup (224 * 601) 0 8 oddLam11 21 = oddAngRow 224 11 21 := by
  cega

/-- The stored row `22` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row022 :
    slotLookup (224 * 601) 0 8 oddLam11 22 = oddAngRow 224 11 22 := by
  cega

/-- The stored row `23` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row023 :
    slotLookup (224 * 601) 0 8 oddLam11 23 = oddAngRow 224 11 23 := by
  cega

/-- The stored row `24` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row024 :
    slotLookup (224 * 601) 0 8 oddLam11 24 = oddAngRow 224 11 24 := by
  cega

/-- The stored row `25` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row025 :
    slotLookup (224 * 601) 0 8 oddLam11 25 = oddAngRow 224 11 25 := by
  cega

/-- The stored row `26` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row026 :
    slotLookup (224 * 601) 0 8 oddLam11 26 = oddAngRow 224 11 26 := by
  cega

/-- The stored row `27` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row027 :
    slotLookup (224 * 601) 0 8 oddLam11 27 = oddAngRow 224 11 27 := by
  cega

/-- The stored row `28` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row028 :
    slotLookup (224 * 601) 0 8 oddLam11 28 = oddAngRow 224 11 28 := by
  cega

/-- The stored row `29` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row029 :
    slotLookup (224 * 601) 0 8 oddLam11 29 = oddAngRow 224 11 29 := by
  cega

/-- The stored row `30` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row030 :
    slotLookup (224 * 601) 0 8 oddLam11 30 = oddAngRow 224 11 30 := by
  cega

/-- The stored row `31` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row031 :
    slotLookup (224 * 601) 0 8 oddLam11 31 = oddAngRow 224 11 31 := by
  cega

/-- The stored row `32` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row032 :
    slotLookup (224 * 601) 0 8 oddLam11 32 = oddAngRow 224 11 32 := by
  cega

/-- The stored row `33` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row033 :
    slotLookup (224 * 601) 0 8 oddLam11 33 = oddAngRow 224 11 33 := by
  cega

/-- The stored row `34` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row034 :
    slotLookup (224 * 601) 0 8 oddLam11 34 = oddAngRow 224 11 34 := by
  cega

/-- The stored row `35` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row035 :
    slotLookup (224 * 601) 0 8 oddLam11 35 = oddAngRow 224 11 35 := by
  cega

/-- The stored row `36` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row036 :
    slotLookup (224 * 601) 0 8 oddLam11 36 = oddAngRow 224 11 36 := by
  cega

/-- The stored row `37` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row037 :
    slotLookup (224 * 601) 0 8 oddLam11 37 = oddAngRow 224 11 37 := by
  cega

/-- The stored row `38` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row038 :
    slotLookup (224 * 601) 0 8 oddLam11 38 = oddAngRow 224 11 38 := by
  cega

/-- The stored row `39` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row039 :
    slotLookup (224 * 601) 0 8 oddLam11 39 = oddAngRow 224 11 39 := by
  cega

/-- The stored row `40` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row040 :
    slotLookup (224 * 601) 0 8 oddLam11 40 = oddAngRow 224 11 40 := by
  cega

/-- The stored row `41` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row041 :
    slotLookup (224 * 601) 0 8 oddLam11 41 = oddAngRow 224 11 41 := by
  cega

/-- The stored row `42` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row042 :
    slotLookup (224 * 601) 0 8 oddLam11 42 = oddAngRow 224 11 42 := by
  cega

/-- The stored row `43` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row043 :
    slotLookup (224 * 601) 0 8 oddLam11 43 = oddAngRow 224 11 43 := by
  cega

/-- The stored row `44` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row044 :
    slotLookup (224 * 601) 0 8 oddLam11 44 = oddAngRow 224 11 44 := by
  cega

/-- The stored row `45` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row045 :
    slotLookup (224 * 601) 0 8 oddLam11 45 = oddAngRow 224 11 45 := by
  cega

/-- The stored row `46` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row046 :
    slotLookup (224 * 601) 0 8 oddLam11 46 = oddAngRow 224 11 46 := by
  cega

/-- The stored row `47` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row047 :
    slotLookup (224 * 601) 0 8 oddLam11 47 = oddAngRow 224 11 47 := by
  cega

/-- The stored row `48` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row048 :
    slotLookup (224 * 601) 0 8 oddLam11 48 = oddAngRow 224 11 48 := by
  cega

/-- The stored row `49` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row049 :
    slotLookup (224 * 601) 0 8 oddLam11 49 = oddAngRow 224 11 49 := by
  cega

/-- The stored rows `0` to `49` of the family `11` of the odd fields are the rows of the program. -/
theorem oddLam11_rows00 {l : ℕ} (h0 : 0 ≤ l) (h1 : l < 50) :
    slotLookup (224 * 601) 0 8 oddLam11 l = oddAngRow 224 11 l := by
  interval_cases l
  exacts [oddLam11_row000, oddLam11_row001, oddLam11_row002, oddLam11_row003, oddLam11_row004,
    oddLam11_row005, oddLam11_row006, oddLam11_row007, oddLam11_row008, oddLam11_row009,
    oddLam11_row010, oddLam11_row011, oddLam11_row012, oddLam11_row013, oddLam11_row014,
    oddLam11_row015, oddLam11_row016, oddLam11_row017, oddLam11_row018, oddLam11_row019,
    oddLam11_row020, oddLam11_row021, oddLam11_row022, oddLam11_row023, oddLam11_row024,
    oddLam11_row025, oddLam11_row026, oddLam11_row027, oddLam11_row028, oddLam11_row029,
    oddLam11_row030, oddLam11_row031, oddLam11_row032, oddLam11_row033, oddLam11_row034,
    oddLam11_row035, oddLam11_row036, oddLam11_row037, oddLam11_row038, oddLam11_row039,
    oddLam11_row040, oddLam11_row041, oddLam11_row042, oddLam11_row043, oddLam11_row044,
    oddLam11_row045, oddLam11_row046, oddLam11_row047, oddLam11_row048, oddLam11_row049]

end NavierStokes.Nonuniqueness.Exact.OddPrograms
