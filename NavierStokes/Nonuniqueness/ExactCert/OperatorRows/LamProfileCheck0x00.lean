/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamProfile0

/-!
# The stored angular rows `0` to `49` of the family `0` of the profile

## Motivation

The literal `opLamP0` of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
was computed by compiled code. Are its rows `0` to `49` the rows of the program?

## The idea

The kernel computes each row `opLamProfileRow 0 l` from the table of central binomial
coefficients and compares it with the stored row, read by `slotLookup`. Each row is one
declaration, because the kernel keeps every value that it computes until the end of a
declaration.

## Main results

One example (the November data).

* `opLamP0_row000` to `opLamP0_row049`: one stored row each is the
  row of the program.
* `opLamP0_rows00`: the same for every row from `0` to `49`.

## Relations

`opLamP0` (`LamProfile0.lean`); `opLamProfileRow`
(`Exact/InverseResidual/NovemberOperator.lean`). `LamRows.lean` collects the blocks.

## What stays open

Nothing in this module. That a row of the program is near the exact coefficients is not part
of this family.
Written by `Computation/Exact/generate-operator-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics

/-- The stored row `0` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row000 :
    slotLookup (224 * 1401) 0 9 opLamP0 0 = opLamProfileRow 0 0 := by
  cega

/-- The stored row `1` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row001 :
    slotLookup (224 * 1401) 0 9 opLamP0 1 = opLamProfileRow 0 1 := by
  cega

/-- The stored row `2` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row002 :
    slotLookup (224 * 1401) 0 9 opLamP0 2 = opLamProfileRow 0 2 := by
  cega

/-- The stored row `3` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row003 :
    slotLookup (224 * 1401) 0 9 opLamP0 3 = opLamProfileRow 0 3 := by
  cega

/-- The stored row `4` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row004 :
    slotLookup (224 * 1401) 0 9 opLamP0 4 = opLamProfileRow 0 4 := by
  cega

/-- The stored row `5` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row005 :
    slotLookup (224 * 1401) 0 9 opLamP0 5 = opLamProfileRow 0 5 := by
  cega

/-- The stored row `6` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row006 :
    slotLookup (224 * 1401) 0 9 opLamP0 6 = opLamProfileRow 0 6 := by
  cega

/-- The stored row `7` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row007 :
    slotLookup (224 * 1401) 0 9 opLamP0 7 = opLamProfileRow 0 7 := by
  cega

/-- The stored row `8` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row008 :
    slotLookup (224 * 1401) 0 9 opLamP0 8 = opLamProfileRow 0 8 := by
  cega

/-- The stored row `9` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row009 :
    slotLookup (224 * 1401) 0 9 opLamP0 9 = opLamProfileRow 0 9 := by
  cega

/-- The stored row `10` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row010 :
    slotLookup (224 * 1401) 0 9 opLamP0 10 = opLamProfileRow 0 10 := by
  cega

/-- The stored row `11` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row011 :
    slotLookup (224 * 1401) 0 9 opLamP0 11 = opLamProfileRow 0 11 := by
  cega

/-- The stored row `12` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row012 :
    slotLookup (224 * 1401) 0 9 opLamP0 12 = opLamProfileRow 0 12 := by
  cega

/-- The stored row `13` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row013 :
    slotLookup (224 * 1401) 0 9 opLamP0 13 = opLamProfileRow 0 13 := by
  cega

/-- The stored row `14` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row014 :
    slotLookup (224 * 1401) 0 9 opLamP0 14 = opLamProfileRow 0 14 := by
  cega

/-- The stored row `15` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row015 :
    slotLookup (224 * 1401) 0 9 opLamP0 15 = opLamProfileRow 0 15 := by
  cega

/-- The stored row `16` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row016 :
    slotLookup (224 * 1401) 0 9 opLamP0 16 = opLamProfileRow 0 16 := by
  cega

/-- The stored row `17` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row017 :
    slotLookup (224 * 1401) 0 9 opLamP0 17 = opLamProfileRow 0 17 := by
  cega

/-- The stored row `18` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row018 :
    slotLookup (224 * 1401) 0 9 opLamP0 18 = opLamProfileRow 0 18 := by
  cega

/-- The stored row `19` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row019 :
    slotLookup (224 * 1401) 0 9 opLamP0 19 = opLamProfileRow 0 19 := by
  cega

/-- The stored row `20` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row020 :
    slotLookup (224 * 1401) 0 9 opLamP0 20 = opLamProfileRow 0 20 := by
  cega

/-- The stored row `21` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row021 :
    slotLookup (224 * 1401) 0 9 opLamP0 21 = opLamProfileRow 0 21 := by
  cega

/-- The stored row `22` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row022 :
    slotLookup (224 * 1401) 0 9 opLamP0 22 = opLamProfileRow 0 22 := by
  cega

/-- The stored row `23` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row023 :
    slotLookup (224 * 1401) 0 9 opLamP0 23 = opLamProfileRow 0 23 := by
  cega

/-- The stored row `24` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row024 :
    slotLookup (224 * 1401) 0 9 opLamP0 24 = opLamProfileRow 0 24 := by
  cega

/-- The stored row `25` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row025 :
    slotLookup (224 * 1401) 0 9 opLamP0 25 = opLamProfileRow 0 25 := by
  cega

/-- The stored row `26` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row026 :
    slotLookup (224 * 1401) 0 9 opLamP0 26 = opLamProfileRow 0 26 := by
  cega

/-- The stored row `27` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row027 :
    slotLookup (224 * 1401) 0 9 opLamP0 27 = opLamProfileRow 0 27 := by
  cega

/-- The stored row `28` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row028 :
    slotLookup (224 * 1401) 0 9 opLamP0 28 = opLamProfileRow 0 28 := by
  cega

/-- The stored row `29` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row029 :
    slotLookup (224 * 1401) 0 9 opLamP0 29 = opLamProfileRow 0 29 := by
  cega

/-- The stored row `30` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row030 :
    slotLookup (224 * 1401) 0 9 opLamP0 30 = opLamProfileRow 0 30 := by
  cega

/-- The stored row `31` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row031 :
    slotLookup (224 * 1401) 0 9 opLamP0 31 = opLamProfileRow 0 31 := by
  cega

/-- The stored row `32` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row032 :
    slotLookup (224 * 1401) 0 9 opLamP0 32 = opLamProfileRow 0 32 := by
  cega

/-- The stored row `33` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row033 :
    slotLookup (224 * 1401) 0 9 opLamP0 33 = opLamProfileRow 0 33 := by
  cega

/-- The stored row `34` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row034 :
    slotLookup (224 * 1401) 0 9 opLamP0 34 = opLamProfileRow 0 34 := by
  cega

/-- The stored row `35` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row035 :
    slotLookup (224 * 1401) 0 9 opLamP0 35 = opLamProfileRow 0 35 := by
  cega

/-- The stored row `36` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row036 :
    slotLookup (224 * 1401) 0 9 opLamP0 36 = opLamProfileRow 0 36 := by
  cega

/-- The stored row `37` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row037 :
    slotLookup (224 * 1401) 0 9 opLamP0 37 = opLamProfileRow 0 37 := by
  cega

/-- The stored row `38` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row038 :
    slotLookup (224 * 1401) 0 9 opLamP0 38 = opLamProfileRow 0 38 := by
  cega

/-- The stored row `39` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row039 :
    slotLookup (224 * 1401) 0 9 opLamP0 39 = opLamProfileRow 0 39 := by
  cega

/-- The stored row `40` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row040 :
    slotLookup (224 * 1401) 0 9 opLamP0 40 = opLamProfileRow 0 40 := by
  cega

/-- The stored row `41` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row041 :
    slotLookup (224 * 1401) 0 9 opLamP0 41 = opLamProfileRow 0 41 := by
  cega

/-- The stored row `42` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row042 :
    slotLookup (224 * 1401) 0 9 opLamP0 42 = opLamProfileRow 0 42 := by
  cega

/-- The stored row `43` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row043 :
    slotLookup (224 * 1401) 0 9 opLamP0 43 = opLamProfileRow 0 43 := by
  cega

/-- The stored row `44` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row044 :
    slotLookup (224 * 1401) 0 9 opLamP0 44 = opLamProfileRow 0 44 := by
  cega

/-- The stored row `45` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row045 :
    slotLookup (224 * 1401) 0 9 opLamP0 45 = opLamProfileRow 0 45 := by
  cega

/-- The stored row `46` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row046 :
    slotLookup (224 * 1401) 0 9 opLamP0 46 = opLamProfileRow 0 46 := by
  cega

/-- The stored row `47` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row047 :
    slotLookup (224 * 1401) 0 9 opLamP0 47 = opLamProfileRow 0 47 := by
  cega

/-- The stored row `48` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row048 :
    slotLookup (224 * 1401) 0 9 opLamP0 48 = opLamProfileRow 0 48 := by
  cega

/-- The stored row `49` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row049 :
    slotLookup (224 * 1401) 0 9 opLamP0 49 = opLamProfileRow 0 49 := by
  cega

/-- The stored rows `0` to `49` of the family `0` of the profile are the rows of the
program. -/
theorem opLamP0_rows00 {l : ℕ} (h0 : 0 ≤ l) (h1 : l < 50) :
    slotLookup (224 * 1401) 0 9 opLamP0 l = opLamProfileRow 0 l := by
  interval_cases l
  exacts [opLamP0_row000, opLamP0_row001, opLamP0_row002, opLamP0_row003, opLamP0_row004,
    opLamP0_row005, opLamP0_row006, opLamP0_row007, opLamP0_row008, opLamP0_row009,
    opLamP0_row010, opLamP0_row011, opLamP0_row012, opLamP0_row013, opLamP0_row014,
    opLamP0_row015, opLamP0_row016, opLamP0_row017, opLamP0_row018, opLamP0_row019,
    opLamP0_row020, opLamP0_row021, opLamP0_row022, opLamP0_row023, opLamP0_row024,
    opLamP0_row025, opLamP0_row026, opLamP0_row027, opLamP0_row028, opLamP0_row029,
    opLamP0_row030, opLamP0_row031, opLamP0_row032, opLamP0_row033, opLamP0_row034,
    opLamP0_row035, opLamP0_row036, opLamP0_row037, opLamP0_row038, opLamP0_row039,
    opLamP0_row040, opLamP0_row041, opLamP0_row042, opLamP0_row043, opLamP0_row044,
    opLamP0_row045, opLamP0_row046, opLamP0_row047, opLamP0_row048, opLamP0_row049]

end NavierStokes.Nonuniqueness.Exact.November
