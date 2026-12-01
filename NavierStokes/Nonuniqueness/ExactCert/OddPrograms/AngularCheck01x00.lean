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
# The stored angular rows `0` to `49` of the family `1` of the odd fields

## Motivation

The literal `oddLam1` (`AngularRows.lean`) was computed when its module was elaborated. Are its
rows `0` to `49` the rows `oddAngRow 224 1 l` of the program?

## The idea

The kernel forms each row of the program and compares it with the stored row: one theorem a row,
so that the kernel never holds more than one row of the program.

## Main results

* `oddLam1_row000` to `oddLam1_row049` (one example each): one stored row is the row of the
  program.
* `oddLam1_rows00`: the same for every row `l` with `0 ≤ l < 50`.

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

/-- The stored row `0` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row000 :
    slotLookup (224 * 601) 0 8 oddLam1 0 = oddAngRow 224 1 0 := by
  cega

/-- The stored row `1` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row001 :
    slotLookup (224 * 601) 0 8 oddLam1 1 = oddAngRow 224 1 1 := by
  cega

/-- The stored row `2` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row002 :
    slotLookup (224 * 601) 0 8 oddLam1 2 = oddAngRow 224 1 2 := by
  cega

/-- The stored row `3` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row003 :
    slotLookup (224 * 601) 0 8 oddLam1 3 = oddAngRow 224 1 3 := by
  cega

/-- The stored row `4` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row004 :
    slotLookup (224 * 601) 0 8 oddLam1 4 = oddAngRow 224 1 4 := by
  cega

/-- The stored row `5` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row005 :
    slotLookup (224 * 601) 0 8 oddLam1 5 = oddAngRow 224 1 5 := by
  cega

/-- The stored row `6` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row006 :
    slotLookup (224 * 601) 0 8 oddLam1 6 = oddAngRow 224 1 6 := by
  cega

/-- The stored row `7` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row007 :
    slotLookup (224 * 601) 0 8 oddLam1 7 = oddAngRow 224 1 7 := by
  cega

/-- The stored row `8` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row008 :
    slotLookup (224 * 601) 0 8 oddLam1 8 = oddAngRow 224 1 8 := by
  cega

/-- The stored row `9` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row009 :
    slotLookup (224 * 601) 0 8 oddLam1 9 = oddAngRow 224 1 9 := by
  cega

/-- The stored row `10` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row010 :
    slotLookup (224 * 601) 0 8 oddLam1 10 = oddAngRow 224 1 10 := by
  cega

/-- The stored row `11` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row011 :
    slotLookup (224 * 601) 0 8 oddLam1 11 = oddAngRow 224 1 11 := by
  cega

/-- The stored row `12` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row012 :
    slotLookup (224 * 601) 0 8 oddLam1 12 = oddAngRow 224 1 12 := by
  cega

/-- The stored row `13` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row013 :
    slotLookup (224 * 601) 0 8 oddLam1 13 = oddAngRow 224 1 13 := by
  cega

/-- The stored row `14` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row014 :
    slotLookup (224 * 601) 0 8 oddLam1 14 = oddAngRow 224 1 14 := by
  cega

/-- The stored row `15` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row015 :
    slotLookup (224 * 601) 0 8 oddLam1 15 = oddAngRow 224 1 15 := by
  cega

/-- The stored row `16` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row016 :
    slotLookup (224 * 601) 0 8 oddLam1 16 = oddAngRow 224 1 16 := by
  cega

/-- The stored row `17` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row017 :
    slotLookup (224 * 601) 0 8 oddLam1 17 = oddAngRow 224 1 17 := by
  cega

/-- The stored row `18` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row018 :
    slotLookup (224 * 601) 0 8 oddLam1 18 = oddAngRow 224 1 18 := by
  cega

/-- The stored row `19` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row019 :
    slotLookup (224 * 601) 0 8 oddLam1 19 = oddAngRow 224 1 19 := by
  cega

/-- The stored row `20` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row020 :
    slotLookup (224 * 601) 0 8 oddLam1 20 = oddAngRow 224 1 20 := by
  cega

/-- The stored row `21` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row021 :
    slotLookup (224 * 601) 0 8 oddLam1 21 = oddAngRow 224 1 21 := by
  cega

/-- The stored row `22` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row022 :
    slotLookup (224 * 601) 0 8 oddLam1 22 = oddAngRow 224 1 22 := by
  cega

/-- The stored row `23` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row023 :
    slotLookup (224 * 601) 0 8 oddLam1 23 = oddAngRow 224 1 23 := by
  cega

/-- The stored row `24` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row024 :
    slotLookup (224 * 601) 0 8 oddLam1 24 = oddAngRow 224 1 24 := by
  cega

/-- The stored row `25` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row025 :
    slotLookup (224 * 601) 0 8 oddLam1 25 = oddAngRow 224 1 25 := by
  cega

/-- The stored row `26` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row026 :
    slotLookup (224 * 601) 0 8 oddLam1 26 = oddAngRow 224 1 26 := by
  cega

/-- The stored row `27` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row027 :
    slotLookup (224 * 601) 0 8 oddLam1 27 = oddAngRow 224 1 27 := by
  cega

/-- The stored row `28` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row028 :
    slotLookup (224 * 601) 0 8 oddLam1 28 = oddAngRow 224 1 28 := by
  cega

/-- The stored row `29` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row029 :
    slotLookup (224 * 601) 0 8 oddLam1 29 = oddAngRow 224 1 29 := by
  cega

/-- The stored row `30` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row030 :
    slotLookup (224 * 601) 0 8 oddLam1 30 = oddAngRow 224 1 30 := by
  cega

/-- The stored row `31` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row031 :
    slotLookup (224 * 601) 0 8 oddLam1 31 = oddAngRow 224 1 31 := by
  cega

/-- The stored row `32` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row032 :
    slotLookup (224 * 601) 0 8 oddLam1 32 = oddAngRow 224 1 32 := by
  cega

/-- The stored row `33` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row033 :
    slotLookup (224 * 601) 0 8 oddLam1 33 = oddAngRow 224 1 33 := by
  cega

/-- The stored row `34` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row034 :
    slotLookup (224 * 601) 0 8 oddLam1 34 = oddAngRow 224 1 34 := by
  cega

/-- The stored row `35` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row035 :
    slotLookup (224 * 601) 0 8 oddLam1 35 = oddAngRow 224 1 35 := by
  cega

/-- The stored row `36` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row036 :
    slotLookup (224 * 601) 0 8 oddLam1 36 = oddAngRow 224 1 36 := by
  cega

/-- The stored row `37` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row037 :
    slotLookup (224 * 601) 0 8 oddLam1 37 = oddAngRow 224 1 37 := by
  cega

/-- The stored row `38` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row038 :
    slotLookup (224 * 601) 0 8 oddLam1 38 = oddAngRow 224 1 38 := by
  cega

/-- The stored row `39` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row039 :
    slotLookup (224 * 601) 0 8 oddLam1 39 = oddAngRow 224 1 39 := by
  cega

/-- The stored row `40` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row040 :
    slotLookup (224 * 601) 0 8 oddLam1 40 = oddAngRow 224 1 40 := by
  cega

/-- The stored row `41` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row041 :
    slotLookup (224 * 601) 0 8 oddLam1 41 = oddAngRow 224 1 41 := by
  cega

/-- The stored row `42` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row042 :
    slotLookup (224 * 601) 0 8 oddLam1 42 = oddAngRow 224 1 42 := by
  cega

/-- The stored row `43` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row043 :
    slotLookup (224 * 601) 0 8 oddLam1 43 = oddAngRow 224 1 43 := by
  cega

/-- The stored row `44` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row044 :
    slotLookup (224 * 601) 0 8 oddLam1 44 = oddAngRow 224 1 44 := by
  cega

/-- The stored row `45` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row045 :
    slotLookup (224 * 601) 0 8 oddLam1 45 = oddAngRow 224 1 45 := by
  cega

/-- The stored row `46` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row046 :
    slotLookup (224 * 601) 0 8 oddLam1 46 = oddAngRow 224 1 46 := by
  cega

/-- The stored row `47` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row047 :
    slotLookup (224 * 601) 0 8 oddLam1 47 = oddAngRow 224 1 47 := by
  cega

/-- The stored row `48` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row048 :
    slotLookup (224 * 601) 0 8 oddLam1 48 = oddAngRow 224 1 48 := by
  cega

/-- The stored row `49` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row049 :
    slotLookup (224 * 601) 0 8 oddLam1 49 = oddAngRow 224 1 49 := by
  cega

/-- The stored rows `0` to `49` of the family `1` of the odd fields are the rows of the program. -/
theorem oddLam1_rows00 {l : ℕ} (h0 : 0 ≤ l) (h1 : l < 50) :
    slotLookup (224 * 601) 0 8 oddLam1 l = oddAngRow 224 1 l := by
  interval_cases l
  exacts [oddLam1_row000, oddLam1_row001, oddLam1_row002, oddLam1_row003, oddLam1_row004,
    oddLam1_row005, oddLam1_row006, oddLam1_row007, oddLam1_row008, oddLam1_row009,
    oddLam1_row010, oddLam1_row011, oddLam1_row012, oddLam1_row013, oddLam1_row014,
    oddLam1_row015, oddLam1_row016, oddLam1_row017, oddLam1_row018, oddLam1_row019,
    oddLam1_row020, oddLam1_row021, oddLam1_row022, oddLam1_row023, oddLam1_row024,
    oddLam1_row025, oddLam1_row026, oddLam1_row027, oddLam1_row028, oddLam1_row029,
    oddLam1_row030, oddLam1_row031, oddLam1_row032, oddLam1_row033, oddLam1_row034,
    oddLam1_row035, oddLam1_row036, oddLam1_row037, oddLam1_row038, oddLam1_row039,
    oddLam1_row040, oddLam1_row041, oddLam1_row042, oddLam1_row043, oddLam1_row044,
    oddLam1_row045, oddLam1_row046, oddLam1_row047, oddLam1_row048, oddLam1_row049]

end NavierStokes.Nonuniqueness.Exact.OddPrograms
