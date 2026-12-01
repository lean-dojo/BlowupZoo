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
# The stored angular rows `0` to `49` of the family `10` of the odd fields

## Motivation

The literal `oddLam10` (`AngularRows.lean`) was computed when its module was elaborated. Are its
rows `0` to `49` the rows `oddAngRow 224 10 l` of the program?

## The idea

The kernel forms each row of the program and compares it with the stored row: one theorem a row,
so that the kernel never holds more than one row of the program.

## Main results

* `oddLam10_row000` to `oddLam10_row049` (one example each): one stored row is the row of the
  program.
* `oddLam10_rows00`: the same for every row `l` with `0 ≤ l < 50`.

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

/-- The stored row `0` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row000 :
    slotLookup (224 * 601) 0 8 oddLam10 0 = oddAngRow 224 10 0 := by
  cega

/-- The stored row `1` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row001 :
    slotLookup (224 * 601) 0 8 oddLam10 1 = oddAngRow 224 10 1 := by
  cega

/-- The stored row `2` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row002 :
    slotLookup (224 * 601) 0 8 oddLam10 2 = oddAngRow 224 10 2 := by
  cega

/-- The stored row `3` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row003 :
    slotLookup (224 * 601) 0 8 oddLam10 3 = oddAngRow 224 10 3 := by
  cega

/-- The stored row `4` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row004 :
    slotLookup (224 * 601) 0 8 oddLam10 4 = oddAngRow 224 10 4 := by
  cega

/-- The stored row `5` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row005 :
    slotLookup (224 * 601) 0 8 oddLam10 5 = oddAngRow 224 10 5 := by
  cega

/-- The stored row `6` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row006 :
    slotLookup (224 * 601) 0 8 oddLam10 6 = oddAngRow 224 10 6 := by
  cega

/-- The stored row `7` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row007 :
    slotLookup (224 * 601) 0 8 oddLam10 7 = oddAngRow 224 10 7 := by
  cega

/-- The stored row `8` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row008 :
    slotLookup (224 * 601) 0 8 oddLam10 8 = oddAngRow 224 10 8 := by
  cega

/-- The stored row `9` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row009 :
    slotLookup (224 * 601) 0 8 oddLam10 9 = oddAngRow 224 10 9 := by
  cega

/-- The stored row `10` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row010 :
    slotLookup (224 * 601) 0 8 oddLam10 10 = oddAngRow 224 10 10 := by
  cega

/-- The stored row `11` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row011 :
    slotLookup (224 * 601) 0 8 oddLam10 11 = oddAngRow 224 10 11 := by
  cega

/-- The stored row `12` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row012 :
    slotLookup (224 * 601) 0 8 oddLam10 12 = oddAngRow 224 10 12 := by
  cega

/-- The stored row `13` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row013 :
    slotLookup (224 * 601) 0 8 oddLam10 13 = oddAngRow 224 10 13 := by
  cega

/-- The stored row `14` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row014 :
    slotLookup (224 * 601) 0 8 oddLam10 14 = oddAngRow 224 10 14 := by
  cega

/-- The stored row `15` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row015 :
    slotLookup (224 * 601) 0 8 oddLam10 15 = oddAngRow 224 10 15 := by
  cega

/-- The stored row `16` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row016 :
    slotLookup (224 * 601) 0 8 oddLam10 16 = oddAngRow 224 10 16 := by
  cega

/-- The stored row `17` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row017 :
    slotLookup (224 * 601) 0 8 oddLam10 17 = oddAngRow 224 10 17 := by
  cega

/-- The stored row `18` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row018 :
    slotLookup (224 * 601) 0 8 oddLam10 18 = oddAngRow 224 10 18 := by
  cega

/-- The stored row `19` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row019 :
    slotLookup (224 * 601) 0 8 oddLam10 19 = oddAngRow 224 10 19 := by
  cega

/-- The stored row `20` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row020 :
    slotLookup (224 * 601) 0 8 oddLam10 20 = oddAngRow 224 10 20 := by
  cega

/-- The stored row `21` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row021 :
    slotLookup (224 * 601) 0 8 oddLam10 21 = oddAngRow 224 10 21 := by
  cega

/-- The stored row `22` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row022 :
    slotLookup (224 * 601) 0 8 oddLam10 22 = oddAngRow 224 10 22 := by
  cega

/-- The stored row `23` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row023 :
    slotLookup (224 * 601) 0 8 oddLam10 23 = oddAngRow 224 10 23 := by
  cega

/-- The stored row `24` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row024 :
    slotLookup (224 * 601) 0 8 oddLam10 24 = oddAngRow 224 10 24 := by
  cega

/-- The stored row `25` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row025 :
    slotLookup (224 * 601) 0 8 oddLam10 25 = oddAngRow 224 10 25 := by
  cega

/-- The stored row `26` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row026 :
    slotLookup (224 * 601) 0 8 oddLam10 26 = oddAngRow 224 10 26 := by
  cega

/-- The stored row `27` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row027 :
    slotLookup (224 * 601) 0 8 oddLam10 27 = oddAngRow 224 10 27 := by
  cega

/-- The stored row `28` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row028 :
    slotLookup (224 * 601) 0 8 oddLam10 28 = oddAngRow 224 10 28 := by
  cega

/-- The stored row `29` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row029 :
    slotLookup (224 * 601) 0 8 oddLam10 29 = oddAngRow 224 10 29 := by
  cega

/-- The stored row `30` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row030 :
    slotLookup (224 * 601) 0 8 oddLam10 30 = oddAngRow 224 10 30 := by
  cega

/-- The stored row `31` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row031 :
    slotLookup (224 * 601) 0 8 oddLam10 31 = oddAngRow 224 10 31 := by
  cega

/-- The stored row `32` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row032 :
    slotLookup (224 * 601) 0 8 oddLam10 32 = oddAngRow 224 10 32 := by
  cega

/-- The stored row `33` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row033 :
    slotLookup (224 * 601) 0 8 oddLam10 33 = oddAngRow 224 10 33 := by
  cega

/-- The stored row `34` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row034 :
    slotLookup (224 * 601) 0 8 oddLam10 34 = oddAngRow 224 10 34 := by
  cega

/-- The stored row `35` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row035 :
    slotLookup (224 * 601) 0 8 oddLam10 35 = oddAngRow 224 10 35 := by
  cega

/-- The stored row `36` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row036 :
    slotLookup (224 * 601) 0 8 oddLam10 36 = oddAngRow 224 10 36 := by
  cega

/-- The stored row `37` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row037 :
    slotLookup (224 * 601) 0 8 oddLam10 37 = oddAngRow 224 10 37 := by
  cega

/-- The stored row `38` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row038 :
    slotLookup (224 * 601) 0 8 oddLam10 38 = oddAngRow 224 10 38 := by
  cega

/-- The stored row `39` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row039 :
    slotLookup (224 * 601) 0 8 oddLam10 39 = oddAngRow 224 10 39 := by
  cega

/-- The stored row `40` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row040 :
    slotLookup (224 * 601) 0 8 oddLam10 40 = oddAngRow 224 10 40 := by
  cega

/-- The stored row `41` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row041 :
    slotLookup (224 * 601) 0 8 oddLam10 41 = oddAngRow 224 10 41 := by
  cega

/-- The stored row `42` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row042 :
    slotLookup (224 * 601) 0 8 oddLam10 42 = oddAngRow 224 10 42 := by
  cega

/-- The stored row `43` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row043 :
    slotLookup (224 * 601) 0 8 oddLam10 43 = oddAngRow 224 10 43 := by
  cega

/-- The stored row `44` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row044 :
    slotLookup (224 * 601) 0 8 oddLam10 44 = oddAngRow 224 10 44 := by
  cega

/-- The stored row `45` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row045 :
    slotLookup (224 * 601) 0 8 oddLam10 45 = oddAngRow 224 10 45 := by
  cega

/-- The stored row `46` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row046 :
    slotLookup (224 * 601) 0 8 oddLam10 46 = oddAngRow 224 10 46 := by
  cega

/-- The stored row `47` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row047 :
    slotLookup (224 * 601) 0 8 oddLam10 47 = oddAngRow 224 10 47 := by
  cega

/-- The stored row `48` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row048 :
    slotLookup (224 * 601) 0 8 oddLam10 48 = oddAngRow 224 10 48 := by
  cega

/-- The stored row `49` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row049 :
    slotLookup (224 * 601) 0 8 oddLam10 49 = oddAngRow 224 10 49 := by
  cega

/-- The stored rows `0` to `49` of the family `10` of the odd fields are the rows of the program. -/
theorem oddLam10_rows00 {l : ℕ} (h0 : 0 ≤ l) (h1 : l < 50) :
    slotLookup (224 * 601) 0 8 oddLam10 l = oddAngRow 224 10 l := by
  interval_cases l
  exacts [oddLam10_row000, oddLam10_row001, oddLam10_row002, oddLam10_row003, oddLam10_row004,
    oddLam10_row005, oddLam10_row006, oddLam10_row007, oddLam10_row008, oddLam10_row009,
    oddLam10_row010, oddLam10_row011, oddLam10_row012, oddLam10_row013, oddLam10_row014,
    oddLam10_row015, oddLam10_row016, oddLam10_row017, oddLam10_row018, oddLam10_row019,
    oddLam10_row020, oddLam10_row021, oddLam10_row022, oddLam10_row023, oddLam10_row024,
    oddLam10_row025, oddLam10_row026, oddLam10_row027, oddLam10_row028, oddLam10_row029,
    oddLam10_row030, oddLam10_row031, oddLam10_row032, oddLam10_row033, oddLam10_row034,
    oddLam10_row035, oddLam10_row036, oddLam10_row037, oddLam10_row038, oddLam10_row039,
    oddLam10_row040, oddLam10_row041, oddLam10_row042, oddLam10_row043, oddLam10_row044,
    oddLam10_row045, oddLam10_row046, oddLam10_row047, oddLam10_row048, oddLam10_row049]

end NavierStokes.Nonuniqueness.Exact.OddPrograms
