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
# The stored angular rows `0` to `49` of the family `3` of the odd fields

## Motivation

The literal `oddLam3` (`AngularRows.lean`) was computed when its module was elaborated. Are its
rows `0` to `49` the rows `oddAngRow 224 3 l` of the program?

## The idea

The kernel forms each row of the program and compares it with the stored row: one theorem a row,
so that the kernel never holds more than one row of the program.

## Main results

* `oddLam3_row000` to `oddLam3_row049` (one example each): one stored row is the row of the
  program.
* `oddLam3_rows00`: the same for every row `l` with `0 ≤ l < 50`.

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

/-- The stored row `0` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row000 :
    slotLookup (224 * 601) 0 8 oddLam3 0 = oddAngRow 224 3 0 := by
  cega

/-- The stored row `1` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row001 :
    slotLookup (224 * 601) 0 8 oddLam3 1 = oddAngRow 224 3 1 := by
  cega

/-- The stored row `2` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row002 :
    slotLookup (224 * 601) 0 8 oddLam3 2 = oddAngRow 224 3 2 := by
  cega

/-- The stored row `3` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row003 :
    slotLookup (224 * 601) 0 8 oddLam3 3 = oddAngRow 224 3 3 := by
  cega

/-- The stored row `4` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row004 :
    slotLookup (224 * 601) 0 8 oddLam3 4 = oddAngRow 224 3 4 := by
  cega

/-- The stored row `5` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row005 :
    slotLookup (224 * 601) 0 8 oddLam3 5 = oddAngRow 224 3 5 := by
  cega

/-- The stored row `6` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row006 :
    slotLookup (224 * 601) 0 8 oddLam3 6 = oddAngRow 224 3 6 := by
  cega

/-- The stored row `7` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row007 :
    slotLookup (224 * 601) 0 8 oddLam3 7 = oddAngRow 224 3 7 := by
  cega

/-- The stored row `8` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row008 :
    slotLookup (224 * 601) 0 8 oddLam3 8 = oddAngRow 224 3 8 := by
  cega

/-- The stored row `9` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row009 :
    slotLookup (224 * 601) 0 8 oddLam3 9 = oddAngRow 224 3 9 := by
  cega

/-- The stored row `10` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row010 :
    slotLookup (224 * 601) 0 8 oddLam3 10 = oddAngRow 224 3 10 := by
  cega

/-- The stored row `11` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row011 :
    slotLookup (224 * 601) 0 8 oddLam3 11 = oddAngRow 224 3 11 := by
  cega

/-- The stored row `12` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row012 :
    slotLookup (224 * 601) 0 8 oddLam3 12 = oddAngRow 224 3 12 := by
  cega

/-- The stored row `13` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row013 :
    slotLookup (224 * 601) 0 8 oddLam3 13 = oddAngRow 224 3 13 := by
  cega

/-- The stored row `14` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row014 :
    slotLookup (224 * 601) 0 8 oddLam3 14 = oddAngRow 224 3 14 := by
  cega

/-- The stored row `15` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row015 :
    slotLookup (224 * 601) 0 8 oddLam3 15 = oddAngRow 224 3 15 := by
  cega

/-- The stored row `16` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row016 :
    slotLookup (224 * 601) 0 8 oddLam3 16 = oddAngRow 224 3 16 := by
  cega

/-- The stored row `17` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row017 :
    slotLookup (224 * 601) 0 8 oddLam3 17 = oddAngRow 224 3 17 := by
  cega

/-- The stored row `18` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row018 :
    slotLookup (224 * 601) 0 8 oddLam3 18 = oddAngRow 224 3 18 := by
  cega

/-- The stored row `19` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row019 :
    slotLookup (224 * 601) 0 8 oddLam3 19 = oddAngRow 224 3 19 := by
  cega

/-- The stored row `20` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row020 :
    slotLookup (224 * 601) 0 8 oddLam3 20 = oddAngRow 224 3 20 := by
  cega

/-- The stored row `21` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row021 :
    slotLookup (224 * 601) 0 8 oddLam3 21 = oddAngRow 224 3 21 := by
  cega

/-- The stored row `22` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row022 :
    slotLookup (224 * 601) 0 8 oddLam3 22 = oddAngRow 224 3 22 := by
  cega

/-- The stored row `23` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row023 :
    slotLookup (224 * 601) 0 8 oddLam3 23 = oddAngRow 224 3 23 := by
  cega

/-- The stored row `24` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row024 :
    slotLookup (224 * 601) 0 8 oddLam3 24 = oddAngRow 224 3 24 := by
  cega

/-- The stored row `25` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row025 :
    slotLookup (224 * 601) 0 8 oddLam3 25 = oddAngRow 224 3 25 := by
  cega

/-- The stored row `26` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row026 :
    slotLookup (224 * 601) 0 8 oddLam3 26 = oddAngRow 224 3 26 := by
  cega

/-- The stored row `27` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row027 :
    slotLookup (224 * 601) 0 8 oddLam3 27 = oddAngRow 224 3 27 := by
  cega

/-- The stored row `28` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row028 :
    slotLookup (224 * 601) 0 8 oddLam3 28 = oddAngRow 224 3 28 := by
  cega

/-- The stored row `29` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row029 :
    slotLookup (224 * 601) 0 8 oddLam3 29 = oddAngRow 224 3 29 := by
  cega

/-- The stored row `30` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row030 :
    slotLookup (224 * 601) 0 8 oddLam3 30 = oddAngRow 224 3 30 := by
  cega

/-- The stored row `31` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row031 :
    slotLookup (224 * 601) 0 8 oddLam3 31 = oddAngRow 224 3 31 := by
  cega

/-- The stored row `32` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row032 :
    slotLookup (224 * 601) 0 8 oddLam3 32 = oddAngRow 224 3 32 := by
  cega

/-- The stored row `33` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row033 :
    slotLookup (224 * 601) 0 8 oddLam3 33 = oddAngRow 224 3 33 := by
  cega

/-- The stored row `34` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row034 :
    slotLookup (224 * 601) 0 8 oddLam3 34 = oddAngRow 224 3 34 := by
  cega

/-- The stored row `35` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row035 :
    slotLookup (224 * 601) 0 8 oddLam3 35 = oddAngRow 224 3 35 := by
  cega

/-- The stored row `36` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row036 :
    slotLookup (224 * 601) 0 8 oddLam3 36 = oddAngRow 224 3 36 := by
  cega

/-- The stored row `37` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row037 :
    slotLookup (224 * 601) 0 8 oddLam3 37 = oddAngRow 224 3 37 := by
  cega

/-- The stored row `38` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row038 :
    slotLookup (224 * 601) 0 8 oddLam3 38 = oddAngRow 224 3 38 := by
  cega

/-- The stored row `39` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row039 :
    slotLookup (224 * 601) 0 8 oddLam3 39 = oddAngRow 224 3 39 := by
  cega

/-- The stored row `40` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row040 :
    slotLookup (224 * 601) 0 8 oddLam3 40 = oddAngRow 224 3 40 := by
  cega

/-- The stored row `41` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row041 :
    slotLookup (224 * 601) 0 8 oddLam3 41 = oddAngRow 224 3 41 := by
  cega

/-- The stored row `42` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row042 :
    slotLookup (224 * 601) 0 8 oddLam3 42 = oddAngRow 224 3 42 := by
  cega

/-- The stored row `43` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row043 :
    slotLookup (224 * 601) 0 8 oddLam3 43 = oddAngRow 224 3 43 := by
  cega

/-- The stored row `44` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row044 :
    slotLookup (224 * 601) 0 8 oddLam3 44 = oddAngRow 224 3 44 := by
  cega

/-- The stored row `45` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row045 :
    slotLookup (224 * 601) 0 8 oddLam3 45 = oddAngRow 224 3 45 := by
  cega

/-- The stored row `46` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row046 :
    slotLookup (224 * 601) 0 8 oddLam3 46 = oddAngRow 224 3 46 := by
  cega

/-- The stored row `47` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row047 :
    slotLookup (224 * 601) 0 8 oddLam3 47 = oddAngRow 224 3 47 := by
  cega

/-- The stored row `48` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row048 :
    slotLookup (224 * 601) 0 8 oddLam3 48 = oddAngRow 224 3 48 := by
  cega

/-- The stored row `49` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row049 :
    slotLookup (224 * 601) 0 8 oddLam3 49 = oddAngRow 224 3 49 := by
  cega

/-- The stored rows `0` to `49` of the family `3` of the odd fields are the rows of the program. -/
theorem oddLam3_rows00 {l : ℕ} (h0 : 0 ≤ l) (h1 : l < 50) :
    slotLookup (224 * 601) 0 8 oddLam3 l = oddAngRow 224 3 l := by
  interval_cases l
  exacts [oddLam3_row000, oddLam3_row001, oddLam3_row002, oddLam3_row003, oddLam3_row004,
    oddLam3_row005, oddLam3_row006, oddLam3_row007, oddLam3_row008, oddLam3_row009,
    oddLam3_row010, oddLam3_row011, oddLam3_row012, oddLam3_row013, oddLam3_row014,
    oddLam3_row015, oddLam3_row016, oddLam3_row017, oddLam3_row018, oddLam3_row019,
    oddLam3_row020, oddLam3_row021, oddLam3_row022, oddLam3_row023, oddLam3_row024,
    oddLam3_row025, oddLam3_row026, oddLam3_row027, oddLam3_row028, oddLam3_row029,
    oddLam3_row030, oddLam3_row031, oddLam3_row032, oddLam3_row033, oddLam3_row034,
    oddLam3_row035, oddLam3_row036, oddLam3_row037, oddLam3_row038, oddLam3_row039,
    oddLam3_row040, oddLam3_row041, oddLam3_row042, oddLam3_row043, oddLam3_row044,
    oddLam3_row045, oddLam3_row046, oddLam3_row047, oddLam3_row048, oddLam3_row049]

end NavierStokes.Nonuniqueness.Exact.OddPrograms
