/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamProfile2

/-!
# The stored angular rows `0` to `49` of the family `2` of the profile

## Motivation

The literal `opLamP2` of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
was computed by compiled code. Are its rows `0` to `49` the rows of the program?

## The idea

The kernel computes each row `opLamProfileRow 2 l` from the table of central binomial
coefficients and compares it with the stored row, read by `slotLookup`. Each row is one
declaration, because the kernel keeps every value that it computes until the end of a
declaration.

## Main results

One example (the November data).

* `opLamP2_row000` to `opLamP2_row049`: one stored row each is the
  row of the program.
* `opLamP2_rows00`: the same for every row from `0` to `49`.

## Relations

`opLamP2` (`LamProfile2.lean`); `opLamProfileRow`
(`Exact/InverseResidual/NovemberOperator.lean`). `LamRows.lean` collects the blocks.

## What stays open

Nothing in this module. That a row of the program is near the exact coefficients is not part
of this family.
Written by `Computation/Exact/generate-operator-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics

/-- The stored row `0` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row000 :
    slotLookup (224 * 1401) 0 9 opLamP2 0 = opLamProfileRow 2 0 := by
  cega

/-- The stored row `1` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row001 :
    slotLookup (224 * 1401) 0 9 opLamP2 1 = opLamProfileRow 2 1 := by
  cega

/-- The stored row `2` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row002 :
    slotLookup (224 * 1401) 0 9 opLamP2 2 = opLamProfileRow 2 2 := by
  cega

/-- The stored row `3` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row003 :
    slotLookup (224 * 1401) 0 9 opLamP2 3 = opLamProfileRow 2 3 := by
  cega

/-- The stored row `4` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row004 :
    slotLookup (224 * 1401) 0 9 opLamP2 4 = opLamProfileRow 2 4 := by
  cega

/-- The stored row `5` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row005 :
    slotLookup (224 * 1401) 0 9 opLamP2 5 = opLamProfileRow 2 5 := by
  cega

/-- The stored row `6` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row006 :
    slotLookup (224 * 1401) 0 9 opLamP2 6 = opLamProfileRow 2 6 := by
  cega

/-- The stored row `7` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row007 :
    slotLookup (224 * 1401) 0 9 opLamP2 7 = opLamProfileRow 2 7 := by
  cega

/-- The stored row `8` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row008 :
    slotLookup (224 * 1401) 0 9 opLamP2 8 = opLamProfileRow 2 8 := by
  cega

/-- The stored row `9` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row009 :
    slotLookup (224 * 1401) 0 9 opLamP2 9 = opLamProfileRow 2 9 := by
  cega

/-- The stored row `10` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row010 :
    slotLookup (224 * 1401) 0 9 opLamP2 10 = opLamProfileRow 2 10 := by
  cega

/-- The stored row `11` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row011 :
    slotLookup (224 * 1401) 0 9 opLamP2 11 = opLamProfileRow 2 11 := by
  cega

/-- The stored row `12` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row012 :
    slotLookup (224 * 1401) 0 9 opLamP2 12 = opLamProfileRow 2 12 := by
  cega

/-- The stored row `13` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row013 :
    slotLookup (224 * 1401) 0 9 opLamP2 13 = opLamProfileRow 2 13 := by
  cega

/-- The stored row `14` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row014 :
    slotLookup (224 * 1401) 0 9 opLamP2 14 = opLamProfileRow 2 14 := by
  cega

/-- The stored row `15` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row015 :
    slotLookup (224 * 1401) 0 9 opLamP2 15 = opLamProfileRow 2 15 := by
  cega

/-- The stored row `16` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row016 :
    slotLookup (224 * 1401) 0 9 opLamP2 16 = opLamProfileRow 2 16 := by
  cega

/-- The stored row `17` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row017 :
    slotLookup (224 * 1401) 0 9 opLamP2 17 = opLamProfileRow 2 17 := by
  cega

/-- The stored row `18` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row018 :
    slotLookup (224 * 1401) 0 9 opLamP2 18 = opLamProfileRow 2 18 := by
  cega

/-- The stored row `19` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row019 :
    slotLookup (224 * 1401) 0 9 opLamP2 19 = opLamProfileRow 2 19 := by
  cega

/-- The stored row `20` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row020 :
    slotLookup (224 * 1401) 0 9 opLamP2 20 = opLamProfileRow 2 20 := by
  cega

/-- The stored row `21` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row021 :
    slotLookup (224 * 1401) 0 9 opLamP2 21 = opLamProfileRow 2 21 := by
  cega

/-- The stored row `22` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row022 :
    slotLookup (224 * 1401) 0 9 opLamP2 22 = opLamProfileRow 2 22 := by
  cega

/-- The stored row `23` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row023 :
    slotLookup (224 * 1401) 0 9 opLamP2 23 = opLamProfileRow 2 23 := by
  cega

/-- The stored row `24` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row024 :
    slotLookup (224 * 1401) 0 9 opLamP2 24 = opLamProfileRow 2 24 := by
  cega

/-- The stored row `25` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row025 :
    slotLookup (224 * 1401) 0 9 opLamP2 25 = opLamProfileRow 2 25 := by
  cega

/-- The stored row `26` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row026 :
    slotLookup (224 * 1401) 0 9 opLamP2 26 = opLamProfileRow 2 26 := by
  cega

/-- The stored row `27` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row027 :
    slotLookup (224 * 1401) 0 9 opLamP2 27 = opLamProfileRow 2 27 := by
  cega

/-- The stored row `28` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row028 :
    slotLookup (224 * 1401) 0 9 opLamP2 28 = opLamProfileRow 2 28 := by
  cega

/-- The stored row `29` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row029 :
    slotLookup (224 * 1401) 0 9 opLamP2 29 = opLamProfileRow 2 29 := by
  cega

/-- The stored row `30` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row030 :
    slotLookup (224 * 1401) 0 9 opLamP2 30 = opLamProfileRow 2 30 := by
  cega

/-- The stored row `31` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row031 :
    slotLookup (224 * 1401) 0 9 opLamP2 31 = opLamProfileRow 2 31 := by
  cega

/-- The stored row `32` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row032 :
    slotLookup (224 * 1401) 0 9 opLamP2 32 = opLamProfileRow 2 32 := by
  cega

/-- The stored row `33` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row033 :
    slotLookup (224 * 1401) 0 9 opLamP2 33 = opLamProfileRow 2 33 := by
  cega

/-- The stored row `34` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row034 :
    slotLookup (224 * 1401) 0 9 opLamP2 34 = opLamProfileRow 2 34 := by
  cega

/-- The stored row `35` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row035 :
    slotLookup (224 * 1401) 0 9 opLamP2 35 = opLamProfileRow 2 35 := by
  cega

/-- The stored row `36` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row036 :
    slotLookup (224 * 1401) 0 9 opLamP2 36 = opLamProfileRow 2 36 := by
  cega

/-- The stored row `37` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row037 :
    slotLookup (224 * 1401) 0 9 opLamP2 37 = opLamProfileRow 2 37 := by
  cega

/-- The stored row `38` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row038 :
    slotLookup (224 * 1401) 0 9 opLamP2 38 = opLamProfileRow 2 38 := by
  cega

/-- The stored row `39` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row039 :
    slotLookup (224 * 1401) 0 9 opLamP2 39 = opLamProfileRow 2 39 := by
  cega

/-- The stored row `40` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row040 :
    slotLookup (224 * 1401) 0 9 opLamP2 40 = opLamProfileRow 2 40 := by
  cega

/-- The stored row `41` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row041 :
    slotLookup (224 * 1401) 0 9 opLamP2 41 = opLamProfileRow 2 41 := by
  cega

/-- The stored row `42` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row042 :
    slotLookup (224 * 1401) 0 9 opLamP2 42 = opLamProfileRow 2 42 := by
  cega

/-- The stored row `43` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row043 :
    slotLookup (224 * 1401) 0 9 opLamP2 43 = opLamProfileRow 2 43 := by
  cega

/-- The stored row `44` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row044 :
    slotLookup (224 * 1401) 0 9 opLamP2 44 = opLamProfileRow 2 44 := by
  cega

/-- The stored row `45` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row045 :
    slotLookup (224 * 1401) 0 9 opLamP2 45 = opLamProfileRow 2 45 := by
  cega

/-- The stored row `46` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row046 :
    slotLookup (224 * 1401) 0 9 opLamP2 46 = opLamProfileRow 2 46 := by
  cega

/-- The stored row `47` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row047 :
    slotLookup (224 * 1401) 0 9 opLamP2 47 = opLamProfileRow 2 47 := by
  cega

/-- The stored row `48` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row048 :
    slotLookup (224 * 1401) 0 9 opLamP2 48 = opLamProfileRow 2 48 := by
  cega

/-- The stored row `49` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row049 :
    slotLookup (224 * 1401) 0 9 opLamP2 49 = opLamProfileRow 2 49 := by
  cega

/-- The stored rows `0` to `49` of the family `2` of the profile are the rows of the
program. -/
theorem opLamP2_rows00 {l : ℕ} (h0 : 0 ≤ l) (h1 : l < 50) :
    slotLookup (224 * 1401) 0 9 opLamP2 l = opLamProfileRow 2 l := by
  interval_cases l
  exacts [opLamP2_row000, opLamP2_row001, opLamP2_row002, opLamP2_row003, opLamP2_row004,
    opLamP2_row005, opLamP2_row006, opLamP2_row007, opLamP2_row008, opLamP2_row009,
    opLamP2_row010, opLamP2_row011, opLamP2_row012, opLamP2_row013, opLamP2_row014,
    opLamP2_row015, opLamP2_row016, opLamP2_row017, opLamP2_row018, opLamP2_row019,
    opLamP2_row020, opLamP2_row021, opLamP2_row022, opLamP2_row023, opLamP2_row024,
    opLamP2_row025, opLamP2_row026, opLamP2_row027, opLamP2_row028, opLamP2_row029,
    opLamP2_row030, opLamP2_row031, opLamP2_row032, opLamP2_row033, opLamP2_row034,
    opLamP2_row035, opLamP2_row036, opLamP2_row037, opLamP2_row038, opLamP2_row039,
    opLamP2_row040, opLamP2_row041, opLamP2_row042, opLamP2_row043, opLamP2_row044,
    opLamP2_row045, opLamP2_row046, opLamP2_row047, opLamP2_row048, opLamP2_row049]

end NavierStokes.Nonuniqueness.Exact.November
