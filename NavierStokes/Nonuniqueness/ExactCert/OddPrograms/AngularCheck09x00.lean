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
# The stored angular rows `0` to `49` of the family `9` of the odd fields

## Motivation

The literal `oddLam9` (`AngularRows.lean`) was computed when its module was elaborated. Are its
rows `0` to `49` the rows `oddAngRow 224 9 l` of the program?

## The idea

The kernel forms each row of the program and compares it with the stored row: one theorem a row,
so that the kernel never holds more than one row of the program.

## Main results

* `oddLam9_row000` to `oddLam9_row049` (one example each): one stored row is the row of the
  program.
* `oddLam9_rows00`: the same for every row `l` with `0 ≤ l < 50`.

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

/-- The stored row `0` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row000 :
    slotLookup (224 * 601) 0 8 oddLam9 0 = oddAngRow 224 9 0 := by
  cega

/-- The stored row `1` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row001 :
    slotLookup (224 * 601) 0 8 oddLam9 1 = oddAngRow 224 9 1 := by
  cega

/-- The stored row `2` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row002 :
    slotLookup (224 * 601) 0 8 oddLam9 2 = oddAngRow 224 9 2 := by
  cega

/-- The stored row `3` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row003 :
    slotLookup (224 * 601) 0 8 oddLam9 3 = oddAngRow 224 9 3 := by
  cega

/-- The stored row `4` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row004 :
    slotLookup (224 * 601) 0 8 oddLam9 4 = oddAngRow 224 9 4 := by
  cega

/-- The stored row `5` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row005 :
    slotLookup (224 * 601) 0 8 oddLam9 5 = oddAngRow 224 9 5 := by
  cega

/-- The stored row `6` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row006 :
    slotLookup (224 * 601) 0 8 oddLam9 6 = oddAngRow 224 9 6 := by
  cega

/-- The stored row `7` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row007 :
    slotLookup (224 * 601) 0 8 oddLam9 7 = oddAngRow 224 9 7 := by
  cega

/-- The stored row `8` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row008 :
    slotLookup (224 * 601) 0 8 oddLam9 8 = oddAngRow 224 9 8 := by
  cega

/-- The stored row `9` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row009 :
    slotLookup (224 * 601) 0 8 oddLam9 9 = oddAngRow 224 9 9 := by
  cega

/-- The stored row `10` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row010 :
    slotLookup (224 * 601) 0 8 oddLam9 10 = oddAngRow 224 9 10 := by
  cega

/-- The stored row `11` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row011 :
    slotLookup (224 * 601) 0 8 oddLam9 11 = oddAngRow 224 9 11 := by
  cega

/-- The stored row `12` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row012 :
    slotLookup (224 * 601) 0 8 oddLam9 12 = oddAngRow 224 9 12 := by
  cega

/-- The stored row `13` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row013 :
    slotLookup (224 * 601) 0 8 oddLam9 13 = oddAngRow 224 9 13 := by
  cega

/-- The stored row `14` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row014 :
    slotLookup (224 * 601) 0 8 oddLam9 14 = oddAngRow 224 9 14 := by
  cega

/-- The stored row `15` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row015 :
    slotLookup (224 * 601) 0 8 oddLam9 15 = oddAngRow 224 9 15 := by
  cega

/-- The stored row `16` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row016 :
    slotLookup (224 * 601) 0 8 oddLam9 16 = oddAngRow 224 9 16 := by
  cega

/-- The stored row `17` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row017 :
    slotLookup (224 * 601) 0 8 oddLam9 17 = oddAngRow 224 9 17 := by
  cega

/-- The stored row `18` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row018 :
    slotLookup (224 * 601) 0 8 oddLam9 18 = oddAngRow 224 9 18 := by
  cega

/-- The stored row `19` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row019 :
    slotLookup (224 * 601) 0 8 oddLam9 19 = oddAngRow 224 9 19 := by
  cega

/-- The stored row `20` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row020 :
    slotLookup (224 * 601) 0 8 oddLam9 20 = oddAngRow 224 9 20 := by
  cega

/-- The stored row `21` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row021 :
    slotLookup (224 * 601) 0 8 oddLam9 21 = oddAngRow 224 9 21 := by
  cega

/-- The stored row `22` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row022 :
    slotLookup (224 * 601) 0 8 oddLam9 22 = oddAngRow 224 9 22 := by
  cega

/-- The stored row `23` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row023 :
    slotLookup (224 * 601) 0 8 oddLam9 23 = oddAngRow 224 9 23 := by
  cega

/-- The stored row `24` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row024 :
    slotLookup (224 * 601) 0 8 oddLam9 24 = oddAngRow 224 9 24 := by
  cega

/-- The stored row `25` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row025 :
    slotLookup (224 * 601) 0 8 oddLam9 25 = oddAngRow 224 9 25 := by
  cega

/-- The stored row `26` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row026 :
    slotLookup (224 * 601) 0 8 oddLam9 26 = oddAngRow 224 9 26 := by
  cega

/-- The stored row `27` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row027 :
    slotLookup (224 * 601) 0 8 oddLam9 27 = oddAngRow 224 9 27 := by
  cega

/-- The stored row `28` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row028 :
    slotLookup (224 * 601) 0 8 oddLam9 28 = oddAngRow 224 9 28 := by
  cega

/-- The stored row `29` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row029 :
    slotLookup (224 * 601) 0 8 oddLam9 29 = oddAngRow 224 9 29 := by
  cega

/-- The stored row `30` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row030 :
    slotLookup (224 * 601) 0 8 oddLam9 30 = oddAngRow 224 9 30 := by
  cega

/-- The stored row `31` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row031 :
    slotLookup (224 * 601) 0 8 oddLam9 31 = oddAngRow 224 9 31 := by
  cega

/-- The stored row `32` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row032 :
    slotLookup (224 * 601) 0 8 oddLam9 32 = oddAngRow 224 9 32 := by
  cega

/-- The stored row `33` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row033 :
    slotLookup (224 * 601) 0 8 oddLam9 33 = oddAngRow 224 9 33 := by
  cega

/-- The stored row `34` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row034 :
    slotLookup (224 * 601) 0 8 oddLam9 34 = oddAngRow 224 9 34 := by
  cega

/-- The stored row `35` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row035 :
    slotLookup (224 * 601) 0 8 oddLam9 35 = oddAngRow 224 9 35 := by
  cega

/-- The stored row `36` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row036 :
    slotLookup (224 * 601) 0 8 oddLam9 36 = oddAngRow 224 9 36 := by
  cega

/-- The stored row `37` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row037 :
    slotLookup (224 * 601) 0 8 oddLam9 37 = oddAngRow 224 9 37 := by
  cega

/-- The stored row `38` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row038 :
    slotLookup (224 * 601) 0 8 oddLam9 38 = oddAngRow 224 9 38 := by
  cega

/-- The stored row `39` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row039 :
    slotLookup (224 * 601) 0 8 oddLam9 39 = oddAngRow 224 9 39 := by
  cega

/-- The stored row `40` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row040 :
    slotLookup (224 * 601) 0 8 oddLam9 40 = oddAngRow 224 9 40 := by
  cega

/-- The stored row `41` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row041 :
    slotLookup (224 * 601) 0 8 oddLam9 41 = oddAngRow 224 9 41 := by
  cega

/-- The stored row `42` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row042 :
    slotLookup (224 * 601) 0 8 oddLam9 42 = oddAngRow 224 9 42 := by
  cega

/-- The stored row `43` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row043 :
    slotLookup (224 * 601) 0 8 oddLam9 43 = oddAngRow 224 9 43 := by
  cega

/-- The stored row `44` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row044 :
    slotLookup (224 * 601) 0 8 oddLam9 44 = oddAngRow 224 9 44 := by
  cega

/-- The stored row `45` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row045 :
    slotLookup (224 * 601) 0 8 oddLam9 45 = oddAngRow 224 9 45 := by
  cega

/-- The stored row `46` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row046 :
    slotLookup (224 * 601) 0 8 oddLam9 46 = oddAngRow 224 9 46 := by
  cega

/-- The stored row `47` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row047 :
    slotLookup (224 * 601) 0 8 oddLam9 47 = oddAngRow 224 9 47 := by
  cega

/-- The stored row `48` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row048 :
    slotLookup (224 * 601) 0 8 oddLam9 48 = oddAngRow 224 9 48 := by
  cega

/-- The stored row `49` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row049 :
    slotLookup (224 * 601) 0 8 oddLam9 49 = oddAngRow 224 9 49 := by
  cega

/-- The stored rows `0` to `49` of the family `9` of the odd fields are the rows of the program. -/
theorem oddLam9_rows00 {l : ℕ} (h0 : 0 ≤ l) (h1 : l < 50) :
    slotLookup (224 * 601) 0 8 oddLam9 l = oddAngRow 224 9 l := by
  interval_cases l
  exacts [oddLam9_row000, oddLam9_row001, oddLam9_row002, oddLam9_row003, oddLam9_row004,
    oddLam9_row005, oddLam9_row006, oddLam9_row007, oddLam9_row008, oddLam9_row009,
    oddLam9_row010, oddLam9_row011, oddLam9_row012, oddLam9_row013, oddLam9_row014,
    oddLam9_row015, oddLam9_row016, oddLam9_row017, oddLam9_row018, oddLam9_row019,
    oddLam9_row020, oddLam9_row021, oddLam9_row022, oddLam9_row023, oddLam9_row024,
    oddLam9_row025, oddLam9_row026, oddLam9_row027, oddLam9_row028, oddLam9_row029,
    oddLam9_row030, oddLam9_row031, oddLam9_row032, oddLam9_row033, oddLam9_row034,
    oddLam9_row035, oddLam9_row036, oddLam9_row037, oddLam9_row038, oddLam9_row039,
    oddLam9_row040, oddLam9_row041, oddLam9_row042, oddLam9_row043, oddLam9_row044,
    oddLam9_row045, oddLam9_row046, oddLam9_row047, oddLam9_row048, oddLam9_row049]

end NavierStokes.Nonuniqueness.Exact.OddPrograms
