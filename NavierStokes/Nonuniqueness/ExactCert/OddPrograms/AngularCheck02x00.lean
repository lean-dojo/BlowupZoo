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
# The stored angular rows `0` to `49` of the family `2` of the odd fields

## Motivation

The literal `oddLam2` (`AngularRows.lean`) was computed when its module was elaborated. Are its
rows `0` to `49` the rows `oddAngRow 224 2 l` of the program?

## The idea

The kernel forms each row of the program and compares it with the stored row: one theorem a row,
so that the kernel never holds more than one row of the program.

## Main results

* `oddLam2_row000` to `oddLam2_row049` (one example each): one stored row is the row of the
  program.
* `oddLam2_rows00`: the same for every row `l` with `0 ≤ l < 50`.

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

/-- The stored row `0` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row000 :
    slotLookup (224 * 601) 0 8 oddLam2 0 = oddAngRow 224 2 0 := by
  cega

/-- The stored row `1` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row001 :
    slotLookup (224 * 601) 0 8 oddLam2 1 = oddAngRow 224 2 1 := by
  cega

/-- The stored row `2` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row002 :
    slotLookup (224 * 601) 0 8 oddLam2 2 = oddAngRow 224 2 2 := by
  cega

/-- The stored row `3` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row003 :
    slotLookup (224 * 601) 0 8 oddLam2 3 = oddAngRow 224 2 3 := by
  cega

/-- The stored row `4` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row004 :
    slotLookup (224 * 601) 0 8 oddLam2 4 = oddAngRow 224 2 4 := by
  cega

/-- The stored row `5` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row005 :
    slotLookup (224 * 601) 0 8 oddLam2 5 = oddAngRow 224 2 5 := by
  cega

/-- The stored row `6` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row006 :
    slotLookup (224 * 601) 0 8 oddLam2 6 = oddAngRow 224 2 6 := by
  cega

/-- The stored row `7` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row007 :
    slotLookup (224 * 601) 0 8 oddLam2 7 = oddAngRow 224 2 7 := by
  cega

/-- The stored row `8` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row008 :
    slotLookup (224 * 601) 0 8 oddLam2 8 = oddAngRow 224 2 8 := by
  cega

/-- The stored row `9` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row009 :
    slotLookup (224 * 601) 0 8 oddLam2 9 = oddAngRow 224 2 9 := by
  cega

/-- The stored row `10` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row010 :
    slotLookup (224 * 601) 0 8 oddLam2 10 = oddAngRow 224 2 10 := by
  cega

/-- The stored row `11` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row011 :
    slotLookup (224 * 601) 0 8 oddLam2 11 = oddAngRow 224 2 11 := by
  cega

/-- The stored row `12` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row012 :
    slotLookup (224 * 601) 0 8 oddLam2 12 = oddAngRow 224 2 12 := by
  cega

/-- The stored row `13` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row013 :
    slotLookup (224 * 601) 0 8 oddLam2 13 = oddAngRow 224 2 13 := by
  cega

/-- The stored row `14` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row014 :
    slotLookup (224 * 601) 0 8 oddLam2 14 = oddAngRow 224 2 14 := by
  cega

/-- The stored row `15` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row015 :
    slotLookup (224 * 601) 0 8 oddLam2 15 = oddAngRow 224 2 15 := by
  cega

/-- The stored row `16` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row016 :
    slotLookup (224 * 601) 0 8 oddLam2 16 = oddAngRow 224 2 16 := by
  cega

/-- The stored row `17` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row017 :
    slotLookup (224 * 601) 0 8 oddLam2 17 = oddAngRow 224 2 17 := by
  cega

/-- The stored row `18` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row018 :
    slotLookup (224 * 601) 0 8 oddLam2 18 = oddAngRow 224 2 18 := by
  cega

/-- The stored row `19` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row019 :
    slotLookup (224 * 601) 0 8 oddLam2 19 = oddAngRow 224 2 19 := by
  cega

/-- The stored row `20` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row020 :
    slotLookup (224 * 601) 0 8 oddLam2 20 = oddAngRow 224 2 20 := by
  cega

/-- The stored row `21` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row021 :
    slotLookup (224 * 601) 0 8 oddLam2 21 = oddAngRow 224 2 21 := by
  cega

/-- The stored row `22` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row022 :
    slotLookup (224 * 601) 0 8 oddLam2 22 = oddAngRow 224 2 22 := by
  cega

/-- The stored row `23` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row023 :
    slotLookup (224 * 601) 0 8 oddLam2 23 = oddAngRow 224 2 23 := by
  cega

/-- The stored row `24` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row024 :
    slotLookup (224 * 601) 0 8 oddLam2 24 = oddAngRow 224 2 24 := by
  cega

/-- The stored row `25` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row025 :
    slotLookup (224 * 601) 0 8 oddLam2 25 = oddAngRow 224 2 25 := by
  cega

/-- The stored row `26` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row026 :
    slotLookup (224 * 601) 0 8 oddLam2 26 = oddAngRow 224 2 26 := by
  cega

/-- The stored row `27` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row027 :
    slotLookup (224 * 601) 0 8 oddLam2 27 = oddAngRow 224 2 27 := by
  cega

/-- The stored row `28` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row028 :
    slotLookup (224 * 601) 0 8 oddLam2 28 = oddAngRow 224 2 28 := by
  cega

/-- The stored row `29` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row029 :
    slotLookup (224 * 601) 0 8 oddLam2 29 = oddAngRow 224 2 29 := by
  cega

/-- The stored row `30` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row030 :
    slotLookup (224 * 601) 0 8 oddLam2 30 = oddAngRow 224 2 30 := by
  cega

/-- The stored row `31` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row031 :
    slotLookup (224 * 601) 0 8 oddLam2 31 = oddAngRow 224 2 31 := by
  cega

/-- The stored row `32` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row032 :
    slotLookup (224 * 601) 0 8 oddLam2 32 = oddAngRow 224 2 32 := by
  cega

/-- The stored row `33` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row033 :
    slotLookup (224 * 601) 0 8 oddLam2 33 = oddAngRow 224 2 33 := by
  cega

/-- The stored row `34` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row034 :
    slotLookup (224 * 601) 0 8 oddLam2 34 = oddAngRow 224 2 34 := by
  cega

/-- The stored row `35` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row035 :
    slotLookup (224 * 601) 0 8 oddLam2 35 = oddAngRow 224 2 35 := by
  cega

/-- The stored row `36` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row036 :
    slotLookup (224 * 601) 0 8 oddLam2 36 = oddAngRow 224 2 36 := by
  cega

/-- The stored row `37` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row037 :
    slotLookup (224 * 601) 0 8 oddLam2 37 = oddAngRow 224 2 37 := by
  cega

/-- The stored row `38` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row038 :
    slotLookup (224 * 601) 0 8 oddLam2 38 = oddAngRow 224 2 38 := by
  cega

/-- The stored row `39` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row039 :
    slotLookup (224 * 601) 0 8 oddLam2 39 = oddAngRow 224 2 39 := by
  cega

/-- The stored row `40` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row040 :
    slotLookup (224 * 601) 0 8 oddLam2 40 = oddAngRow 224 2 40 := by
  cega

/-- The stored row `41` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row041 :
    slotLookup (224 * 601) 0 8 oddLam2 41 = oddAngRow 224 2 41 := by
  cega

/-- The stored row `42` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row042 :
    slotLookup (224 * 601) 0 8 oddLam2 42 = oddAngRow 224 2 42 := by
  cega

/-- The stored row `43` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row043 :
    slotLookup (224 * 601) 0 8 oddLam2 43 = oddAngRow 224 2 43 := by
  cega

/-- The stored row `44` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row044 :
    slotLookup (224 * 601) 0 8 oddLam2 44 = oddAngRow 224 2 44 := by
  cega

/-- The stored row `45` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row045 :
    slotLookup (224 * 601) 0 8 oddLam2 45 = oddAngRow 224 2 45 := by
  cega

/-- The stored row `46` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row046 :
    slotLookup (224 * 601) 0 8 oddLam2 46 = oddAngRow 224 2 46 := by
  cega

/-- The stored row `47` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row047 :
    slotLookup (224 * 601) 0 8 oddLam2 47 = oddAngRow 224 2 47 := by
  cega

/-- The stored row `48` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row048 :
    slotLookup (224 * 601) 0 8 oddLam2 48 = oddAngRow 224 2 48 := by
  cega

/-- The stored row `49` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row049 :
    slotLookup (224 * 601) 0 8 oddLam2 49 = oddAngRow 224 2 49 := by
  cega

/-- The stored rows `0` to `49` of the family `2` of the odd fields are the rows of the program. -/
theorem oddLam2_rows00 {l : ℕ} (h0 : 0 ≤ l) (h1 : l < 50) :
    slotLookup (224 * 601) 0 8 oddLam2 l = oddAngRow 224 2 l := by
  interval_cases l
  exacts [oddLam2_row000, oddLam2_row001, oddLam2_row002, oddLam2_row003, oddLam2_row004,
    oddLam2_row005, oddLam2_row006, oddLam2_row007, oddLam2_row008, oddLam2_row009,
    oddLam2_row010, oddLam2_row011, oddLam2_row012, oddLam2_row013, oddLam2_row014,
    oddLam2_row015, oddLam2_row016, oddLam2_row017, oddLam2_row018, oddLam2_row019,
    oddLam2_row020, oddLam2_row021, oddLam2_row022, oddLam2_row023, oddLam2_row024,
    oddLam2_row025, oddLam2_row026, oddLam2_row027, oddLam2_row028, oddLam2_row029,
    oddLam2_row030, oddLam2_row031, oddLam2_row032, oddLam2_row033, oddLam2_row034,
    oddLam2_row035, oddLam2_row036, oddLam2_row037, oddLam2_row038, oddLam2_row039,
    oddLam2_row040, oddLam2_row041, oddLam2_row042, oddLam2_row043, oddLam2_row044,
    oddLam2_row045, oddLam2_row046, oddLam2_row047, oddLam2_row048, oddLam2_row049]

end NavierStokes.Nonuniqueness.Exact.OddPrograms
