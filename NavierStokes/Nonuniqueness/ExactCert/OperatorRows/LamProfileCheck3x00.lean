/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamProfile3

/-!
# The stored angular rows `0` to `49` of the family `3` of the profile

## Motivation

The literal `opLamP3` of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
was computed by compiled code. Are its rows `0` to `49` the rows of the program?

## The idea

The kernel computes each row `opLamProfileRow 3 l` from the table of central binomial
coefficients and compares it with the stored row, read by `slotLookup`. Each row is one
declaration, because the kernel keeps every value that it computes until the end of a
declaration.

## Main results

One example (the November data).

* `opLamP3_row000` to `opLamP3_row049`: one stored row each is the
  row of the program.
* `opLamP3_rows00`: the same for every row from `0` to `49`.

## Relations

`opLamP3` (`LamProfile3.lean`); `opLamProfileRow`
(`Exact/InverseResidual/NovemberOperator.lean`). `LamRows.lean` collects the blocks.

## What stays open

Nothing in this module. That a row of the program is near the exact coefficients is not part
of this family.
Written by `Computation/Exact/generate-operator-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics

/-- The stored row `0` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row000 :
    slotLookup (224 * 1401) 0 9 opLamP3 0 = opLamProfileRow 3 0 := by
  cega

/-- The stored row `1` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row001 :
    slotLookup (224 * 1401) 0 9 opLamP3 1 = opLamProfileRow 3 1 := by
  cega

/-- The stored row `2` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row002 :
    slotLookup (224 * 1401) 0 9 opLamP3 2 = opLamProfileRow 3 2 := by
  cega

/-- The stored row `3` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row003 :
    slotLookup (224 * 1401) 0 9 opLamP3 3 = opLamProfileRow 3 3 := by
  cega

/-- The stored row `4` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row004 :
    slotLookup (224 * 1401) 0 9 opLamP3 4 = opLamProfileRow 3 4 := by
  cega

/-- The stored row `5` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row005 :
    slotLookup (224 * 1401) 0 9 opLamP3 5 = opLamProfileRow 3 5 := by
  cega

/-- The stored row `6` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row006 :
    slotLookup (224 * 1401) 0 9 opLamP3 6 = opLamProfileRow 3 6 := by
  cega

/-- The stored row `7` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row007 :
    slotLookup (224 * 1401) 0 9 opLamP3 7 = opLamProfileRow 3 7 := by
  cega

/-- The stored row `8` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row008 :
    slotLookup (224 * 1401) 0 9 opLamP3 8 = opLamProfileRow 3 8 := by
  cega

/-- The stored row `9` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row009 :
    slotLookup (224 * 1401) 0 9 opLamP3 9 = opLamProfileRow 3 9 := by
  cega

/-- The stored row `10` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row010 :
    slotLookup (224 * 1401) 0 9 opLamP3 10 = opLamProfileRow 3 10 := by
  cega

/-- The stored row `11` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row011 :
    slotLookup (224 * 1401) 0 9 opLamP3 11 = opLamProfileRow 3 11 := by
  cega

/-- The stored row `12` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row012 :
    slotLookup (224 * 1401) 0 9 opLamP3 12 = opLamProfileRow 3 12 := by
  cega

/-- The stored row `13` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row013 :
    slotLookup (224 * 1401) 0 9 opLamP3 13 = opLamProfileRow 3 13 := by
  cega

/-- The stored row `14` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row014 :
    slotLookup (224 * 1401) 0 9 opLamP3 14 = opLamProfileRow 3 14 := by
  cega

/-- The stored row `15` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row015 :
    slotLookup (224 * 1401) 0 9 opLamP3 15 = opLamProfileRow 3 15 := by
  cega

/-- The stored row `16` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row016 :
    slotLookup (224 * 1401) 0 9 opLamP3 16 = opLamProfileRow 3 16 := by
  cega

/-- The stored row `17` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row017 :
    slotLookup (224 * 1401) 0 9 opLamP3 17 = opLamProfileRow 3 17 := by
  cega

/-- The stored row `18` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row018 :
    slotLookup (224 * 1401) 0 9 opLamP3 18 = opLamProfileRow 3 18 := by
  cega

/-- The stored row `19` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row019 :
    slotLookup (224 * 1401) 0 9 opLamP3 19 = opLamProfileRow 3 19 := by
  cega

/-- The stored row `20` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row020 :
    slotLookup (224 * 1401) 0 9 opLamP3 20 = opLamProfileRow 3 20 := by
  cega

/-- The stored row `21` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row021 :
    slotLookup (224 * 1401) 0 9 opLamP3 21 = opLamProfileRow 3 21 := by
  cega

/-- The stored row `22` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row022 :
    slotLookup (224 * 1401) 0 9 opLamP3 22 = opLamProfileRow 3 22 := by
  cega

/-- The stored row `23` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row023 :
    slotLookup (224 * 1401) 0 9 opLamP3 23 = opLamProfileRow 3 23 := by
  cega

/-- The stored row `24` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row024 :
    slotLookup (224 * 1401) 0 9 opLamP3 24 = opLamProfileRow 3 24 := by
  cega

/-- The stored row `25` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row025 :
    slotLookup (224 * 1401) 0 9 opLamP3 25 = opLamProfileRow 3 25 := by
  cega

/-- The stored row `26` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row026 :
    slotLookup (224 * 1401) 0 9 opLamP3 26 = opLamProfileRow 3 26 := by
  cega

/-- The stored row `27` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row027 :
    slotLookup (224 * 1401) 0 9 opLamP3 27 = opLamProfileRow 3 27 := by
  cega

/-- The stored row `28` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row028 :
    slotLookup (224 * 1401) 0 9 opLamP3 28 = opLamProfileRow 3 28 := by
  cega

/-- The stored row `29` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row029 :
    slotLookup (224 * 1401) 0 9 opLamP3 29 = opLamProfileRow 3 29 := by
  cega

/-- The stored row `30` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row030 :
    slotLookup (224 * 1401) 0 9 opLamP3 30 = opLamProfileRow 3 30 := by
  cega

/-- The stored row `31` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row031 :
    slotLookup (224 * 1401) 0 9 opLamP3 31 = opLamProfileRow 3 31 := by
  cega

/-- The stored row `32` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row032 :
    slotLookup (224 * 1401) 0 9 opLamP3 32 = opLamProfileRow 3 32 := by
  cega

/-- The stored row `33` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row033 :
    slotLookup (224 * 1401) 0 9 opLamP3 33 = opLamProfileRow 3 33 := by
  cega

/-- The stored row `34` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row034 :
    slotLookup (224 * 1401) 0 9 opLamP3 34 = opLamProfileRow 3 34 := by
  cega

/-- The stored row `35` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row035 :
    slotLookup (224 * 1401) 0 9 opLamP3 35 = opLamProfileRow 3 35 := by
  cega

/-- The stored row `36` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row036 :
    slotLookup (224 * 1401) 0 9 opLamP3 36 = opLamProfileRow 3 36 := by
  cega

/-- The stored row `37` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row037 :
    slotLookup (224 * 1401) 0 9 opLamP3 37 = opLamProfileRow 3 37 := by
  cega

/-- The stored row `38` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row038 :
    slotLookup (224 * 1401) 0 9 opLamP3 38 = opLamProfileRow 3 38 := by
  cega

/-- The stored row `39` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row039 :
    slotLookup (224 * 1401) 0 9 opLamP3 39 = opLamProfileRow 3 39 := by
  cega

/-- The stored row `40` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row040 :
    slotLookup (224 * 1401) 0 9 opLamP3 40 = opLamProfileRow 3 40 := by
  cega

/-- The stored row `41` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row041 :
    slotLookup (224 * 1401) 0 9 opLamP3 41 = opLamProfileRow 3 41 := by
  cega

/-- The stored row `42` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row042 :
    slotLookup (224 * 1401) 0 9 opLamP3 42 = opLamProfileRow 3 42 := by
  cega

/-- The stored row `43` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row043 :
    slotLookup (224 * 1401) 0 9 opLamP3 43 = opLamProfileRow 3 43 := by
  cega

/-- The stored row `44` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row044 :
    slotLookup (224 * 1401) 0 9 opLamP3 44 = opLamProfileRow 3 44 := by
  cega

/-- The stored row `45` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row045 :
    slotLookup (224 * 1401) 0 9 opLamP3 45 = opLamProfileRow 3 45 := by
  cega

/-- The stored row `46` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row046 :
    slotLookup (224 * 1401) 0 9 opLamP3 46 = opLamProfileRow 3 46 := by
  cega

/-- The stored row `47` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row047 :
    slotLookup (224 * 1401) 0 9 opLamP3 47 = opLamProfileRow 3 47 := by
  cega

/-- The stored row `48` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row048 :
    slotLookup (224 * 1401) 0 9 opLamP3 48 = opLamProfileRow 3 48 := by
  cega

/-- The stored row `49` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row049 :
    slotLookup (224 * 1401) 0 9 opLamP3 49 = opLamProfileRow 3 49 := by
  cega

/-- The stored rows `0` to `49` of the family `3` of the profile are the rows of the
program. -/
theorem opLamP3_rows00 {l : ℕ} (h0 : 0 ≤ l) (h1 : l < 50) :
    slotLookup (224 * 1401) 0 9 opLamP3 l = opLamProfileRow 3 l := by
  interval_cases l
  exacts [opLamP3_row000, opLamP3_row001, opLamP3_row002, opLamP3_row003, opLamP3_row004,
    opLamP3_row005, opLamP3_row006, opLamP3_row007, opLamP3_row008, opLamP3_row009,
    opLamP3_row010, opLamP3_row011, opLamP3_row012, opLamP3_row013, opLamP3_row014,
    opLamP3_row015, opLamP3_row016, opLamP3_row017, opLamP3_row018, opLamP3_row019,
    opLamP3_row020, opLamP3_row021, opLamP3_row022, opLamP3_row023, opLamP3_row024,
    opLamP3_row025, opLamP3_row026, opLamP3_row027, opLamP3_row028, opLamP3_row029,
    opLamP3_row030, opLamP3_row031, opLamP3_row032, opLamP3_row033, opLamP3_row034,
    opLamP3_row035, opLamP3_row036, opLamP3_row037, opLamP3_row038, opLamP3_row039,
    opLamP3_row040, opLamP3_row041, opLamP3_row042, opLamP3_row043, opLamP3_row044,
    opLamP3_row045, opLamP3_row046, opLamP3_row047, opLamP3_row048, opLamP3_row049]

end NavierStokes.Nonuniqueness.Exact.November
