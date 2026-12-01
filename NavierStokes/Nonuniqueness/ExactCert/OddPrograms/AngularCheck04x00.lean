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
# The stored angular rows `0` to `49` of the family `4` of the odd fields

## Motivation

The literal `oddLam4` (`AngularRows.lean`) was computed when its module was elaborated. Are its
rows `0` to `49` the rows `oddAngRow 224 4 l` of the program?

## The idea

The kernel forms each row of the program and compares it with the stored row: one theorem a row,
so that the kernel never holds more than one row of the program.

## Main results

* `oddLam4_row000` to `oddLam4_row049` (one example each): one stored row is the row of the
  program.
* `oddLam4_rows00`: the same for every row `l` with `0 ≤ l < 50`.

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

/-- The stored row `0` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row000 :
    slotLookup (224 * 601) 0 8 oddLam4 0 = oddAngRow 224 4 0 := by
  cega

/-- The stored row `1` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row001 :
    slotLookup (224 * 601) 0 8 oddLam4 1 = oddAngRow 224 4 1 := by
  cega

/-- The stored row `2` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row002 :
    slotLookup (224 * 601) 0 8 oddLam4 2 = oddAngRow 224 4 2 := by
  cega

/-- The stored row `3` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row003 :
    slotLookup (224 * 601) 0 8 oddLam4 3 = oddAngRow 224 4 3 := by
  cega

/-- The stored row `4` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row004 :
    slotLookup (224 * 601) 0 8 oddLam4 4 = oddAngRow 224 4 4 := by
  cega

/-- The stored row `5` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row005 :
    slotLookup (224 * 601) 0 8 oddLam4 5 = oddAngRow 224 4 5 := by
  cega

/-- The stored row `6` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row006 :
    slotLookup (224 * 601) 0 8 oddLam4 6 = oddAngRow 224 4 6 := by
  cega

/-- The stored row `7` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row007 :
    slotLookup (224 * 601) 0 8 oddLam4 7 = oddAngRow 224 4 7 := by
  cega

/-- The stored row `8` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row008 :
    slotLookup (224 * 601) 0 8 oddLam4 8 = oddAngRow 224 4 8 := by
  cega

/-- The stored row `9` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row009 :
    slotLookup (224 * 601) 0 8 oddLam4 9 = oddAngRow 224 4 9 := by
  cega

/-- The stored row `10` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row010 :
    slotLookup (224 * 601) 0 8 oddLam4 10 = oddAngRow 224 4 10 := by
  cega

/-- The stored row `11` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row011 :
    slotLookup (224 * 601) 0 8 oddLam4 11 = oddAngRow 224 4 11 := by
  cega

/-- The stored row `12` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row012 :
    slotLookup (224 * 601) 0 8 oddLam4 12 = oddAngRow 224 4 12 := by
  cega

/-- The stored row `13` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row013 :
    slotLookup (224 * 601) 0 8 oddLam4 13 = oddAngRow 224 4 13 := by
  cega

/-- The stored row `14` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row014 :
    slotLookup (224 * 601) 0 8 oddLam4 14 = oddAngRow 224 4 14 := by
  cega

/-- The stored row `15` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row015 :
    slotLookup (224 * 601) 0 8 oddLam4 15 = oddAngRow 224 4 15 := by
  cega

/-- The stored row `16` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row016 :
    slotLookup (224 * 601) 0 8 oddLam4 16 = oddAngRow 224 4 16 := by
  cega

/-- The stored row `17` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row017 :
    slotLookup (224 * 601) 0 8 oddLam4 17 = oddAngRow 224 4 17 := by
  cega

/-- The stored row `18` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row018 :
    slotLookup (224 * 601) 0 8 oddLam4 18 = oddAngRow 224 4 18 := by
  cega

/-- The stored row `19` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row019 :
    slotLookup (224 * 601) 0 8 oddLam4 19 = oddAngRow 224 4 19 := by
  cega

/-- The stored row `20` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row020 :
    slotLookup (224 * 601) 0 8 oddLam4 20 = oddAngRow 224 4 20 := by
  cega

/-- The stored row `21` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row021 :
    slotLookup (224 * 601) 0 8 oddLam4 21 = oddAngRow 224 4 21 := by
  cega

/-- The stored row `22` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row022 :
    slotLookup (224 * 601) 0 8 oddLam4 22 = oddAngRow 224 4 22 := by
  cega

/-- The stored row `23` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row023 :
    slotLookup (224 * 601) 0 8 oddLam4 23 = oddAngRow 224 4 23 := by
  cega

/-- The stored row `24` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row024 :
    slotLookup (224 * 601) 0 8 oddLam4 24 = oddAngRow 224 4 24 := by
  cega

/-- The stored row `25` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row025 :
    slotLookup (224 * 601) 0 8 oddLam4 25 = oddAngRow 224 4 25 := by
  cega

/-- The stored row `26` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row026 :
    slotLookup (224 * 601) 0 8 oddLam4 26 = oddAngRow 224 4 26 := by
  cega

/-- The stored row `27` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row027 :
    slotLookup (224 * 601) 0 8 oddLam4 27 = oddAngRow 224 4 27 := by
  cega

/-- The stored row `28` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row028 :
    slotLookup (224 * 601) 0 8 oddLam4 28 = oddAngRow 224 4 28 := by
  cega

/-- The stored row `29` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row029 :
    slotLookup (224 * 601) 0 8 oddLam4 29 = oddAngRow 224 4 29 := by
  cega

/-- The stored row `30` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row030 :
    slotLookup (224 * 601) 0 8 oddLam4 30 = oddAngRow 224 4 30 := by
  cega

/-- The stored row `31` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row031 :
    slotLookup (224 * 601) 0 8 oddLam4 31 = oddAngRow 224 4 31 := by
  cega

/-- The stored row `32` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row032 :
    slotLookup (224 * 601) 0 8 oddLam4 32 = oddAngRow 224 4 32 := by
  cega

/-- The stored row `33` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row033 :
    slotLookup (224 * 601) 0 8 oddLam4 33 = oddAngRow 224 4 33 := by
  cega

/-- The stored row `34` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row034 :
    slotLookup (224 * 601) 0 8 oddLam4 34 = oddAngRow 224 4 34 := by
  cega

/-- The stored row `35` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row035 :
    slotLookup (224 * 601) 0 8 oddLam4 35 = oddAngRow 224 4 35 := by
  cega

/-- The stored row `36` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row036 :
    slotLookup (224 * 601) 0 8 oddLam4 36 = oddAngRow 224 4 36 := by
  cega

/-- The stored row `37` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row037 :
    slotLookup (224 * 601) 0 8 oddLam4 37 = oddAngRow 224 4 37 := by
  cega

/-- The stored row `38` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row038 :
    slotLookup (224 * 601) 0 8 oddLam4 38 = oddAngRow 224 4 38 := by
  cega

/-- The stored row `39` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row039 :
    slotLookup (224 * 601) 0 8 oddLam4 39 = oddAngRow 224 4 39 := by
  cega

/-- The stored row `40` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row040 :
    slotLookup (224 * 601) 0 8 oddLam4 40 = oddAngRow 224 4 40 := by
  cega

/-- The stored row `41` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row041 :
    slotLookup (224 * 601) 0 8 oddLam4 41 = oddAngRow 224 4 41 := by
  cega

/-- The stored row `42` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row042 :
    slotLookup (224 * 601) 0 8 oddLam4 42 = oddAngRow 224 4 42 := by
  cega

/-- The stored row `43` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row043 :
    slotLookup (224 * 601) 0 8 oddLam4 43 = oddAngRow 224 4 43 := by
  cega

/-- The stored row `44` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row044 :
    slotLookup (224 * 601) 0 8 oddLam4 44 = oddAngRow 224 4 44 := by
  cega

/-- The stored row `45` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row045 :
    slotLookup (224 * 601) 0 8 oddLam4 45 = oddAngRow 224 4 45 := by
  cega

/-- The stored row `46` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row046 :
    slotLookup (224 * 601) 0 8 oddLam4 46 = oddAngRow 224 4 46 := by
  cega

/-- The stored row `47` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row047 :
    slotLookup (224 * 601) 0 8 oddLam4 47 = oddAngRow 224 4 47 := by
  cega

/-- The stored row `48` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row048 :
    slotLookup (224 * 601) 0 8 oddLam4 48 = oddAngRow 224 4 48 := by
  cega

/-- The stored row `49` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row049 :
    slotLookup (224 * 601) 0 8 oddLam4 49 = oddAngRow 224 4 49 := by
  cega

/-- The stored rows `0` to `49` of the family `4` of the odd fields are the rows of the program. -/
theorem oddLam4_rows00 {l : ℕ} (h0 : 0 ≤ l) (h1 : l < 50) :
    slotLookup (224 * 601) 0 8 oddLam4 l = oddAngRow 224 4 l := by
  interval_cases l
  exacts [oddLam4_row000, oddLam4_row001, oddLam4_row002, oddLam4_row003, oddLam4_row004,
    oddLam4_row005, oddLam4_row006, oddLam4_row007, oddLam4_row008, oddLam4_row009,
    oddLam4_row010, oddLam4_row011, oddLam4_row012, oddLam4_row013, oddLam4_row014,
    oddLam4_row015, oddLam4_row016, oddLam4_row017, oddLam4_row018, oddLam4_row019,
    oddLam4_row020, oddLam4_row021, oddLam4_row022, oddLam4_row023, oddLam4_row024,
    oddLam4_row025, oddLam4_row026, oddLam4_row027, oddLam4_row028, oddLam4_row029,
    oddLam4_row030, oddLam4_row031, oddLam4_row032, oddLam4_row033, oddLam4_row034,
    oddLam4_row035, oddLam4_row036, oddLam4_row037, oddLam4_row038, oddLam4_row039,
    oddLam4_row040, oddLam4_row041, oddLam4_row042, oddLam4_row043, oddLam4_row044,
    oddLam4_row045, oddLam4_row046, oddLam4_row047, oddLam4_row048, oddLam4_row049]

end NavierStokes.Nonuniqueness.Exact.OddPrograms
