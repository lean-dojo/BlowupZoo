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
# The stored angular rows `0` to `49` of the family `0` of the odd fields

## Motivation

The literal `oddLam0` (`AngularRows.lean`) was computed when its module was elaborated. Are its
rows `0` to `49` the rows `oddAngRow 224 0 l` of the program?

## The idea

The kernel forms each row of the program and compares it with the stored row: one theorem a row,
so that the kernel never holds more than one row of the program.

## Main results

* `oddLam0_row000` to `oddLam0_row049` (one example each): one stored row is the row of the
  program.
* `oddLam0_rows00`: the same for every row `l` with `0 ≤ l < 50`.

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

/-- The stored row `0` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row000 :
    slotLookup (224 * 601) 0 8 oddLam0 0 = oddAngRow 224 0 0 := by
  cega

/-- The stored row `1` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row001 :
    slotLookup (224 * 601) 0 8 oddLam0 1 = oddAngRow 224 0 1 := by
  cega

/-- The stored row `2` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row002 :
    slotLookup (224 * 601) 0 8 oddLam0 2 = oddAngRow 224 0 2 := by
  cega

/-- The stored row `3` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row003 :
    slotLookup (224 * 601) 0 8 oddLam0 3 = oddAngRow 224 0 3 := by
  cega

/-- The stored row `4` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row004 :
    slotLookup (224 * 601) 0 8 oddLam0 4 = oddAngRow 224 0 4 := by
  cega

/-- The stored row `5` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row005 :
    slotLookup (224 * 601) 0 8 oddLam0 5 = oddAngRow 224 0 5 := by
  cega

/-- The stored row `6` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row006 :
    slotLookup (224 * 601) 0 8 oddLam0 6 = oddAngRow 224 0 6 := by
  cega

/-- The stored row `7` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row007 :
    slotLookup (224 * 601) 0 8 oddLam0 7 = oddAngRow 224 0 7 := by
  cega

/-- The stored row `8` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row008 :
    slotLookup (224 * 601) 0 8 oddLam0 8 = oddAngRow 224 0 8 := by
  cega

/-- The stored row `9` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row009 :
    slotLookup (224 * 601) 0 8 oddLam0 9 = oddAngRow 224 0 9 := by
  cega

/-- The stored row `10` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row010 :
    slotLookup (224 * 601) 0 8 oddLam0 10 = oddAngRow 224 0 10 := by
  cega

/-- The stored row `11` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row011 :
    slotLookup (224 * 601) 0 8 oddLam0 11 = oddAngRow 224 0 11 := by
  cega

/-- The stored row `12` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row012 :
    slotLookup (224 * 601) 0 8 oddLam0 12 = oddAngRow 224 0 12 := by
  cega

/-- The stored row `13` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row013 :
    slotLookup (224 * 601) 0 8 oddLam0 13 = oddAngRow 224 0 13 := by
  cega

/-- The stored row `14` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row014 :
    slotLookup (224 * 601) 0 8 oddLam0 14 = oddAngRow 224 0 14 := by
  cega

/-- The stored row `15` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row015 :
    slotLookup (224 * 601) 0 8 oddLam0 15 = oddAngRow 224 0 15 := by
  cega

/-- The stored row `16` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row016 :
    slotLookup (224 * 601) 0 8 oddLam0 16 = oddAngRow 224 0 16 := by
  cega

/-- The stored row `17` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row017 :
    slotLookup (224 * 601) 0 8 oddLam0 17 = oddAngRow 224 0 17 := by
  cega

/-- The stored row `18` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row018 :
    slotLookup (224 * 601) 0 8 oddLam0 18 = oddAngRow 224 0 18 := by
  cega

/-- The stored row `19` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row019 :
    slotLookup (224 * 601) 0 8 oddLam0 19 = oddAngRow 224 0 19 := by
  cega

/-- The stored row `20` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row020 :
    slotLookup (224 * 601) 0 8 oddLam0 20 = oddAngRow 224 0 20 := by
  cega

/-- The stored row `21` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row021 :
    slotLookup (224 * 601) 0 8 oddLam0 21 = oddAngRow 224 0 21 := by
  cega

/-- The stored row `22` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row022 :
    slotLookup (224 * 601) 0 8 oddLam0 22 = oddAngRow 224 0 22 := by
  cega

/-- The stored row `23` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row023 :
    slotLookup (224 * 601) 0 8 oddLam0 23 = oddAngRow 224 0 23 := by
  cega

/-- The stored row `24` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row024 :
    slotLookup (224 * 601) 0 8 oddLam0 24 = oddAngRow 224 0 24 := by
  cega

/-- The stored row `25` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row025 :
    slotLookup (224 * 601) 0 8 oddLam0 25 = oddAngRow 224 0 25 := by
  cega

/-- The stored row `26` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row026 :
    slotLookup (224 * 601) 0 8 oddLam0 26 = oddAngRow 224 0 26 := by
  cega

/-- The stored row `27` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row027 :
    slotLookup (224 * 601) 0 8 oddLam0 27 = oddAngRow 224 0 27 := by
  cega

/-- The stored row `28` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row028 :
    slotLookup (224 * 601) 0 8 oddLam0 28 = oddAngRow 224 0 28 := by
  cega

/-- The stored row `29` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row029 :
    slotLookup (224 * 601) 0 8 oddLam0 29 = oddAngRow 224 0 29 := by
  cega

/-- The stored row `30` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row030 :
    slotLookup (224 * 601) 0 8 oddLam0 30 = oddAngRow 224 0 30 := by
  cega

/-- The stored row `31` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row031 :
    slotLookup (224 * 601) 0 8 oddLam0 31 = oddAngRow 224 0 31 := by
  cega

/-- The stored row `32` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row032 :
    slotLookup (224 * 601) 0 8 oddLam0 32 = oddAngRow 224 0 32 := by
  cega

/-- The stored row `33` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row033 :
    slotLookup (224 * 601) 0 8 oddLam0 33 = oddAngRow 224 0 33 := by
  cega

/-- The stored row `34` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row034 :
    slotLookup (224 * 601) 0 8 oddLam0 34 = oddAngRow 224 0 34 := by
  cega

/-- The stored row `35` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row035 :
    slotLookup (224 * 601) 0 8 oddLam0 35 = oddAngRow 224 0 35 := by
  cega

/-- The stored row `36` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row036 :
    slotLookup (224 * 601) 0 8 oddLam0 36 = oddAngRow 224 0 36 := by
  cega

/-- The stored row `37` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row037 :
    slotLookup (224 * 601) 0 8 oddLam0 37 = oddAngRow 224 0 37 := by
  cega

/-- The stored row `38` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row038 :
    slotLookup (224 * 601) 0 8 oddLam0 38 = oddAngRow 224 0 38 := by
  cega

/-- The stored row `39` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row039 :
    slotLookup (224 * 601) 0 8 oddLam0 39 = oddAngRow 224 0 39 := by
  cega

/-- The stored row `40` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row040 :
    slotLookup (224 * 601) 0 8 oddLam0 40 = oddAngRow 224 0 40 := by
  cega

/-- The stored row `41` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row041 :
    slotLookup (224 * 601) 0 8 oddLam0 41 = oddAngRow 224 0 41 := by
  cega

/-- The stored row `42` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row042 :
    slotLookup (224 * 601) 0 8 oddLam0 42 = oddAngRow 224 0 42 := by
  cega

/-- The stored row `43` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row043 :
    slotLookup (224 * 601) 0 8 oddLam0 43 = oddAngRow 224 0 43 := by
  cega

/-- The stored row `44` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row044 :
    slotLookup (224 * 601) 0 8 oddLam0 44 = oddAngRow 224 0 44 := by
  cega

/-- The stored row `45` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row045 :
    slotLookup (224 * 601) 0 8 oddLam0 45 = oddAngRow 224 0 45 := by
  cega

/-- The stored row `46` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row046 :
    slotLookup (224 * 601) 0 8 oddLam0 46 = oddAngRow 224 0 46 := by
  cega

/-- The stored row `47` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row047 :
    slotLookup (224 * 601) 0 8 oddLam0 47 = oddAngRow 224 0 47 := by
  cega

/-- The stored row `48` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row048 :
    slotLookup (224 * 601) 0 8 oddLam0 48 = oddAngRow 224 0 48 := by
  cega

/-- The stored row `49` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row049 :
    slotLookup (224 * 601) 0 8 oddLam0 49 = oddAngRow 224 0 49 := by
  cega

/-- The stored rows `0` to `49` of the family `0` of the odd fields are the rows of the program. -/
theorem oddLam0_rows00 {l : ℕ} (h0 : 0 ≤ l) (h1 : l < 50) :
    slotLookup (224 * 601) 0 8 oddLam0 l = oddAngRow 224 0 l := by
  interval_cases l
  exacts [oddLam0_row000, oddLam0_row001, oddLam0_row002, oddLam0_row003, oddLam0_row004,
    oddLam0_row005, oddLam0_row006, oddLam0_row007, oddLam0_row008, oddLam0_row009,
    oddLam0_row010, oddLam0_row011, oddLam0_row012, oddLam0_row013, oddLam0_row014,
    oddLam0_row015, oddLam0_row016, oddLam0_row017, oddLam0_row018, oddLam0_row019,
    oddLam0_row020, oddLam0_row021, oddLam0_row022, oddLam0_row023, oddLam0_row024,
    oddLam0_row025, oddLam0_row026, oddLam0_row027, oddLam0_row028, oddLam0_row029,
    oddLam0_row030, oddLam0_row031, oddLam0_row032, oddLam0_row033, oddLam0_row034,
    oddLam0_row035, oddLam0_row036, oddLam0_row037, oddLam0_row038, oddLam0_row039,
    oddLam0_row040, oddLam0_row041, oddLam0_row042, oddLam0_row043, oddLam0_row044,
    oddLam0_row045, oddLam0_row046, oddLam0_row047, oddLam0_row048, oddLam0_row049]

end NavierStokes.Nonuniqueness.Exact.OddPrograms
