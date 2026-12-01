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
# The stored angular rows `0` to `49` of the family `12` of the odd fields

## Motivation

The literal `oddLam12` (`AngularRows.lean`) was computed when its module was elaborated. Are its
rows `0` to `49` the rows `oddAngRow 224 12 l` of the program?

## The idea

The kernel forms each row of the program and compares it with the stored row: one theorem a row,
so that the kernel never holds more than one row of the program.

## Main results

* `oddLam12_row000` to `oddLam12_row049` (one example each): one stored row is the row of the
  program.
* `oddLam12_rows00`: the same for every row `l` with `0 ≤ l < 50`.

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

/-- The stored row `0` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row000 :
    slotLookup (224 * 601) 0 8 oddLam12 0 = oddAngRow 224 12 0 := by
  cega

/-- The stored row `1` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row001 :
    slotLookup (224 * 601) 0 8 oddLam12 1 = oddAngRow 224 12 1 := by
  cega

/-- The stored row `2` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row002 :
    slotLookup (224 * 601) 0 8 oddLam12 2 = oddAngRow 224 12 2 := by
  cega

/-- The stored row `3` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row003 :
    slotLookup (224 * 601) 0 8 oddLam12 3 = oddAngRow 224 12 3 := by
  cega

/-- The stored row `4` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row004 :
    slotLookup (224 * 601) 0 8 oddLam12 4 = oddAngRow 224 12 4 := by
  cega

/-- The stored row `5` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row005 :
    slotLookup (224 * 601) 0 8 oddLam12 5 = oddAngRow 224 12 5 := by
  cega

/-- The stored row `6` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row006 :
    slotLookup (224 * 601) 0 8 oddLam12 6 = oddAngRow 224 12 6 := by
  cega

/-- The stored row `7` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row007 :
    slotLookup (224 * 601) 0 8 oddLam12 7 = oddAngRow 224 12 7 := by
  cega

/-- The stored row `8` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row008 :
    slotLookup (224 * 601) 0 8 oddLam12 8 = oddAngRow 224 12 8 := by
  cega

/-- The stored row `9` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row009 :
    slotLookup (224 * 601) 0 8 oddLam12 9 = oddAngRow 224 12 9 := by
  cega

/-- The stored row `10` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row010 :
    slotLookup (224 * 601) 0 8 oddLam12 10 = oddAngRow 224 12 10 := by
  cega

/-- The stored row `11` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row011 :
    slotLookup (224 * 601) 0 8 oddLam12 11 = oddAngRow 224 12 11 := by
  cega

/-- The stored row `12` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row012 :
    slotLookup (224 * 601) 0 8 oddLam12 12 = oddAngRow 224 12 12 := by
  cega

/-- The stored row `13` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row013 :
    slotLookup (224 * 601) 0 8 oddLam12 13 = oddAngRow 224 12 13 := by
  cega

/-- The stored row `14` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row014 :
    slotLookup (224 * 601) 0 8 oddLam12 14 = oddAngRow 224 12 14 := by
  cega

/-- The stored row `15` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row015 :
    slotLookup (224 * 601) 0 8 oddLam12 15 = oddAngRow 224 12 15 := by
  cega

/-- The stored row `16` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row016 :
    slotLookup (224 * 601) 0 8 oddLam12 16 = oddAngRow 224 12 16 := by
  cega

/-- The stored row `17` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row017 :
    slotLookup (224 * 601) 0 8 oddLam12 17 = oddAngRow 224 12 17 := by
  cega

/-- The stored row `18` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row018 :
    slotLookup (224 * 601) 0 8 oddLam12 18 = oddAngRow 224 12 18 := by
  cega

/-- The stored row `19` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row019 :
    slotLookup (224 * 601) 0 8 oddLam12 19 = oddAngRow 224 12 19 := by
  cega

/-- The stored row `20` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row020 :
    slotLookup (224 * 601) 0 8 oddLam12 20 = oddAngRow 224 12 20 := by
  cega

/-- The stored row `21` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row021 :
    slotLookup (224 * 601) 0 8 oddLam12 21 = oddAngRow 224 12 21 := by
  cega

/-- The stored row `22` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row022 :
    slotLookup (224 * 601) 0 8 oddLam12 22 = oddAngRow 224 12 22 := by
  cega

/-- The stored row `23` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row023 :
    slotLookup (224 * 601) 0 8 oddLam12 23 = oddAngRow 224 12 23 := by
  cega

/-- The stored row `24` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row024 :
    slotLookup (224 * 601) 0 8 oddLam12 24 = oddAngRow 224 12 24 := by
  cega

/-- The stored row `25` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row025 :
    slotLookup (224 * 601) 0 8 oddLam12 25 = oddAngRow 224 12 25 := by
  cega

/-- The stored row `26` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row026 :
    slotLookup (224 * 601) 0 8 oddLam12 26 = oddAngRow 224 12 26 := by
  cega

/-- The stored row `27` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row027 :
    slotLookup (224 * 601) 0 8 oddLam12 27 = oddAngRow 224 12 27 := by
  cega

/-- The stored row `28` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row028 :
    slotLookup (224 * 601) 0 8 oddLam12 28 = oddAngRow 224 12 28 := by
  cega

/-- The stored row `29` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row029 :
    slotLookup (224 * 601) 0 8 oddLam12 29 = oddAngRow 224 12 29 := by
  cega

/-- The stored row `30` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row030 :
    slotLookup (224 * 601) 0 8 oddLam12 30 = oddAngRow 224 12 30 := by
  cega

/-- The stored row `31` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row031 :
    slotLookup (224 * 601) 0 8 oddLam12 31 = oddAngRow 224 12 31 := by
  cega

/-- The stored row `32` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row032 :
    slotLookup (224 * 601) 0 8 oddLam12 32 = oddAngRow 224 12 32 := by
  cega

/-- The stored row `33` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row033 :
    slotLookup (224 * 601) 0 8 oddLam12 33 = oddAngRow 224 12 33 := by
  cega

/-- The stored row `34` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row034 :
    slotLookup (224 * 601) 0 8 oddLam12 34 = oddAngRow 224 12 34 := by
  cega

/-- The stored row `35` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row035 :
    slotLookup (224 * 601) 0 8 oddLam12 35 = oddAngRow 224 12 35 := by
  cega

/-- The stored row `36` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row036 :
    slotLookup (224 * 601) 0 8 oddLam12 36 = oddAngRow 224 12 36 := by
  cega

/-- The stored row `37` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row037 :
    slotLookup (224 * 601) 0 8 oddLam12 37 = oddAngRow 224 12 37 := by
  cega

/-- The stored row `38` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row038 :
    slotLookup (224 * 601) 0 8 oddLam12 38 = oddAngRow 224 12 38 := by
  cega

/-- The stored row `39` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row039 :
    slotLookup (224 * 601) 0 8 oddLam12 39 = oddAngRow 224 12 39 := by
  cega

/-- The stored row `40` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row040 :
    slotLookup (224 * 601) 0 8 oddLam12 40 = oddAngRow 224 12 40 := by
  cega

/-- The stored row `41` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row041 :
    slotLookup (224 * 601) 0 8 oddLam12 41 = oddAngRow 224 12 41 := by
  cega

/-- The stored row `42` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row042 :
    slotLookup (224 * 601) 0 8 oddLam12 42 = oddAngRow 224 12 42 := by
  cega

/-- The stored row `43` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row043 :
    slotLookup (224 * 601) 0 8 oddLam12 43 = oddAngRow 224 12 43 := by
  cega

/-- The stored row `44` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row044 :
    slotLookup (224 * 601) 0 8 oddLam12 44 = oddAngRow 224 12 44 := by
  cega

/-- The stored row `45` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row045 :
    slotLookup (224 * 601) 0 8 oddLam12 45 = oddAngRow 224 12 45 := by
  cega

/-- The stored row `46` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row046 :
    slotLookup (224 * 601) 0 8 oddLam12 46 = oddAngRow 224 12 46 := by
  cega

/-- The stored row `47` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row047 :
    slotLookup (224 * 601) 0 8 oddLam12 47 = oddAngRow 224 12 47 := by
  cega

/-- The stored row `48` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row048 :
    slotLookup (224 * 601) 0 8 oddLam12 48 = oddAngRow 224 12 48 := by
  cega

/-- The stored row `49` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row049 :
    slotLookup (224 * 601) 0 8 oddLam12 49 = oddAngRow 224 12 49 := by
  cega

/-- The stored rows `0` to `49` of the family `12` of the odd fields are the rows of the program. -/
theorem oddLam12_rows00 {l : ℕ} (h0 : 0 ≤ l) (h1 : l < 50) :
    slotLookup (224 * 601) 0 8 oddLam12 l = oddAngRow 224 12 l := by
  interval_cases l
  exacts [oddLam12_row000, oddLam12_row001, oddLam12_row002, oddLam12_row003, oddLam12_row004,
    oddLam12_row005, oddLam12_row006, oddLam12_row007, oddLam12_row008, oddLam12_row009,
    oddLam12_row010, oddLam12_row011, oddLam12_row012, oddLam12_row013, oddLam12_row014,
    oddLam12_row015, oddLam12_row016, oddLam12_row017, oddLam12_row018, oddLam12_row019,
    oddLam12_row020, oddLam12_row021, oddLam12_row022, oddLam12_row023, oddLam12_row024,
    oddLam12_row025, oddLam12_row026, oddLam12_row027, oddLam12_row028, oddLam12_row029,
    oddLam12_row030, oddLam12_row031, oddLam12_row032, oddLam12_row033, oddLam12_row034,
    oddLam12_row035, oddLam12_row036, oddLam12_row037, oddLam12_row038, oddLam12_row039,
    oddLam12_row040, oddLam12_row041, oddLam12_row042, oddLam12_row043, oddLam12_row044,
    oddLam12_row045, oddLam12_row046, oddLam12_row047, oddLam12_row048, oddLam12_row049]

end NavierStokes.Nonuniqueness.Exact.OddPrograms
