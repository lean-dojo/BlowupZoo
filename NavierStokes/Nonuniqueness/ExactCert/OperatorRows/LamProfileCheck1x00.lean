/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamProfile1

/-!
# The stored angular rows `0` to `49` of the family `1` of the profile

## Motivation

The literal `opLamP1` of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
was computed by compiled code. Are its rows `0` to `49` the rows of the program?

## The idea

The kernel computes each row `opLamProfileRow 1 l` from the table of central binomial
coefficients and compares it with the stored row, read by `slotLookup`. Each row is one
declaration, because the kernel keeps every value that it computes until the end of a
declaration.

## Main results

One example (the November data).

* `opLamP1_row000` to `opLamP1_row049`: one stored row each is the
  row of the program.
* `opLamP1_rows00`: the same for every row from `0` to `49`.

## Relations

`opLamP1` (`LamProfile1.lean`); `opLamProfileRow`
(`Exact/InverseResidual/NovemberOperator.lean`). `LamRows.lean` collects the blocks.

## What stays open

Nothing in this module. That a row of the program is near the exact coefficients is not part
of this family.
Written by `Computation/Exact/generate-operator-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics

/-- The stored row `0` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row000 :
    slotLookup (224 * 1401) 0 9 opLamP1 0 = opLamProfileRow 1 0 := by
  cega

/-- The stored row `1` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row001 :
    slotLookup (224 * 1401) 0 9 opLamP1 1 = opLamProfileRow 1 1 := by
  cega

/-- The stored row `2` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row002 :
    slotLookup (224 * 1401) 0 9 opLamP1 2 = opLamProfileRow 1 2 := by
  cega

/-- The stored row `3` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row003 :
    slotLookup (224 * 1401) 0 9 opLamP1 3 = opLamProfileRow 1 3 := by
  cega

/-- The stored row `4` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row004 :
    slotLookup (224 * 1401) 0 9 opLamP1 4 = opLamProfileRow 1 4 := by
  cega

/-- The stored row `5` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row005 :
    slotLookup (224 * 1401) 0 9 opLamP1 5 = opLamProfileRow 1 5 := by
  cega

/-- The stored row `6` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row006 :
    slotLookup (224 * 1401) 0 9 opLamP1 6 = opLamProfileRow 1 6 := by
  cega

/-- The stored row `7` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row007 :
    slotLookup (224 * 1401) 0 9 opLamP1 7 = opLamProfileRow 1 7 := by
  cega

/-- The stored row `8` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row008 :
    slotLookup (224 * 1401) 0 9 opLamP1 8 = opLamProfileRow 1 8 := by
  cega

/-- The stored row `9` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row009 :
    slotLookup (224 * 1401) 0 9 opLamP1 9 = opLamProfileRow 1 9 := by
  cega

/-- The stored row `10` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row010 :
    slotLookup (224 * 1401) 0 9 opLamP1 10 = opLamProfileRow 1 10 := by
  cega

/-- The stored row `11` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row011 :
    slotLookup (224 * 1401) 0 9 opLamP1 11 = opLamProfileRow 1 11 := by
  cega

/-- The stored row `12` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row012 :
    slotLookup (224 * 1401) 0 9 opLamP1 12 = opLamProfileRow 1 12 := by
  cega

/-- The stored row `13` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row013 :
    slotLookup (224 * 1401) 0 9 opLamP1 13 = opLamProfileRow 1 13 := by
  cega

/-- The stored row `14` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row014 :
    slotLookup (224 * 1401) 0 9 opLamP1 14 = opLamProfileRow 1 14 := by
  cega

/-- The stored row `15` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row015 :
    slotLookup (224 * 1401) 0 9 opLamP1 15 = opLamProfileRow 1 15 := by
  cega

/-- The stored row `16` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row016 :
    slotLookup (224 * 1401) 0 9 opLamP1 16 = opLamProfileRow 1 16 := by
  cega

/-- The stored row `17` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row017 :
    slotLookup (224 * 1401) 0 9 opLamP1 17 = opLamProfileRow 1 17 := by
  cega

/-- The stored row `18` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row018 :
    slotLookup (224 * 1401) 0 9 opLamP1 18 = opLamProfileRow 1 18 := by
  cega

/-- The stored row `19` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row019 :
    slotLookup (224 * 1401) 0 9 opLamP1 19 = opLamProfileRow 1 19 := by
  cega

/-- The stored row `20` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row020 :
    slotLookup (224 * 1401) 0 9 opLamP1 20 = opLamProfileRow 1 20 := by
  cega

/-- The stored row `21` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row021 :
    slotLookup (224 * 1401) 0 9 opLamP1 21 = opLamProfileRow 1 21 := by
  cega

/-- The stored row `22` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row022 :
    slotLookup (224 * 1401) 0 9 opLamP1 22 = opLamProfileRow 1 22 := by
  cega

/-- The stored row `23` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row023 :
    slotLookup (224 * 1401) 0 9 opLamP1 23 = opLamProfileRow 1 23 := by
  cega

/-- The stored row `24` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row024 :
    slotLookup (224 * 1401) 0 9 opLamP1 24 = opLamProfileRow 1 24 := by
  cega

/-- The stored row `25` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row025 :
    slotLookup (224 * 1401) 0 9 opLamP1 25 = opLamProfileRow 1 25 := by
  cega

/-- The stored row `26` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row026 :
    slotLookup (224 * 1401) 0 9 opLamP1 26 = opLamProfileRow 1 26 := by
  cega

/-- The stored row `27` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row027 :
    slotLookup (224 * 1401) 0 9 opLamP1 27 = opLamProfileRow 1 27 := by
  cega

/-- The stored row `28` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row028 :
    slotLookup (224 * 1401) 0 9 opLamP1 28 = opLamProfileRow 1 28 := by
  cega

/-- The stored row `29` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row029 :
    slotLookup (224 * 1401) 0 9 opLamP1 29 = opLamProfileRow 1 29 := by
  cega

/-- The stored row `30` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row030 :
    slotLookup (224 * 1401) 0 9 opLamP1 30 = opLamProfileRow 1 30 := by
  cega

/-- The stored row `31` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row031 :
    slotLookup (224 * 1401) 0 9 opLamP1 31 = opLamProfileRow 1 31 := by
  cega

/-- The stored row `32` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row032 :
    slotLookup (224 * 1401) 0 9 opLamP1 32 = opLamProfileRow 1 32 := by
  cega

/-- The stored row `33` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row033 :
    slotLookup (224 * 1401) 0 9 opLamP1 33 = opLamProfileRow 1 33 := by
  cega

/-- The stored row `34` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row034 :
    slotLookup (224 * 1401) 0 9 opLamP1 34 = opLamProfileRow 1 34 := by
  cega

/-- The stored row `35` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row035 :
    slotLookup (224 * 1401) 0 9 opLamP1 35 = opLamProfileRow 1 35 := by
  cega

/-- The stored row `36` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row036 :
    slotLookup (224 * 1401) 0 9 opLamP1 36 = opLamProfileRow 1 36 := by
  cega

/-- The stored row `37` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row037 :
    slotLookup (224 * 1401) 0 9 opLamP1 37 = opLamProfileRow 1 37 := by
  cega

/-- The stored row `38` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row038 :
    slotLookup (224 * 1401) 0 9 opLamP1 38 = opLamProfileRow 1 38 := by
  cega

/-- The stored row `39` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row039 :
    slotLookup (224 * 1401) 0 9 opLamP1 39 = opLamProfileRow 1 39 := by
  cega

/-- The stored row `40` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row040 :
    slotLookup (224 * 1401) 0 9 opLamP1 40 = opLamProfileRow 1 40 := by
  cega

/-- The stored row `41` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row041 :
    slotLookup (224 * 1401) 0 9 opLamP1 41 = opLamProfileRow 1 41 := by
  cega

/-- The stored row `42` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row042 :
    slotLookup (224 * 1401) 0 9 opLamP1 42 = opLamProfileRow 1 42 := by
  cega

/-- The stored row `43` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row043 :
    slotLookup (224 * 1401) 0 9 opLamP1 43 = opLamProfileRow 1 43 := by
  cega

/-- The stored row `44` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row044 :
    slotLookup (224 * 1401) 0 9 opLamP1 44 = opLamProfileRow 1 44 := by
  cega

/-- The stored row `45` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row045 :
    slotLookup (224 * 1401) 0 9 opLamP1 45 = opLamProfileRow 1 45 := by
  cega

/-- The stored row `46` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row046 :
    slotLookup (224 * 1401) 0 9 opLamP1 46 = opLamProfileRow 1 46 := by
  cega

/-- The stored row `47` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row047 :
    slotLookup (224 * 1401) 0 9 opLamP1 47 = opLamProfileRow 1 47 := by
  cega

/-- The stored row `48` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row048 :
    slotLookup (224 * 1401) 0 9 opLamP1 48 = opLamProfileRow 1 48 := by
  cega

/-- The stored row `49` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row049 :
    slotLookup (224 * 1401) 0 9 opLamP1 49 = opLamProfileRow 1 49 := by
  cega

/-- The stored rows `0` to `49` of the family `1` of the profile are the rows of the
program. -/
theorem opLamP1_rows00 {l : ℕ} (h0 : 0 ≤ l) (h1 : l < 50) :
    slotLookup (224 * 1401) 0 9 opLamP1 l = opLamProfileRow 1 l := by
  interval_cases l
  exacts [opLamP1_row000, opLamP1_row001, opLamP1_row002, opLamP1_row003, opLamP1_row004,
    opLamP1_row005, opLamP1_row006, opLamP1_row007, opLamP1_row008, opLamP1_row009,
    opLamP1_row010, opLamP1_row011, opLamP1_row012, opLamP1_row013, opLamP1_row014,
    opLamP1_row015, opLamP1_row016, opLamP1_row017, opLamP1_row018, opLamP1_row019,
    opLamP1_row020, opLamP1_row021, opLamP1_row022, opLamP1_row023, opLamP1_row024,
    opLamP1_row025, opLamP1_row026, opLamP1_row027, opLamP1_row028, opLamP1_row029,
    opLamP1_row030, opLamP1_row031, opLamP1_row032, opLamP1_row033, opLamP1_row034,
    opLamP1_row035, opLamP1_row036, opLamP1_row037, opLamP1_row038, opLamP1_row039,
    opLamP1_row040, opLamP1_row041, opLamP1_row042, opLamP1_row043, opLamP1_row044,
    opLamP1_row045, opLamP1_row046, opLamP1_row047, opLamP1_row048, opLamP1_row049]

end NavierStokes.Nonuniqueness.Exact.November
