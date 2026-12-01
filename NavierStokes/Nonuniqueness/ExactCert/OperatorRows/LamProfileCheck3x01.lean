/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamProfile3

/-!
# The stored angular rows `50` to `99` of the family `3` of the profile

## Motivation

The literal `opLamP3` of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
was computed by compiled code. Are its rows `50` to `99` the rows of the program?

## The idea

The kernel computes each row `opLamProfileRow 3 l` from the table of central binomial
coefficients and compares it with the stored row, read by `slotLookup`. Each row is one
declaration, because the kernel keeps every value that it computes until the end of a
declaration.

## Main results

One example (the November data).

* `opLamP3_row050` to `opLamP3_row099`: one stored row each is the
  row of the program.
* `opLamP3_rows01`: the same for every row from `50` to `99`.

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

/-- The stored row `50` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row050 :
    slotLookup (224 * 1401) 0 9 opLamP3 50 = opLamProfileRow 3 50 := by
  cega

/-- The stored row `51` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row051 :
    slotLookup (224 * 1401) 0 9 opLamP3 51 = opLamProfileRow 3 51 := by
  cega

/-- The stored row `52` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row052 :
    slotLookup (224 * 1401) 0 9 opLamP3 52 = opLamProfileRow 3 52 := by
  cega

/-- The stored row `53` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row053 :
    slotLookup (224 * 1401) 0 9 opLamP3 53 = opLamProfileRow 3 53 := by
  cega

/-- The stored row `54` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row054 :
    slotLookup (224 * 1401) 0 9 opLamP3 54 = opLamProfileRow 3 54 := by
  cega

/-- The stored row `55` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row055 :
    slotLookup (224 * 1401) 0 9 opLamP3 55 = opLamProfileRow 3 55 := by
  cega

/-- The stored row `56` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row056 :
    slotLookup (224 * 1401) 0 9 opLamP3 56 = opLamProfileRow 3 56 := by
  cega

/-- The stored row `57` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row057 :
    slotLookup (224 * 1401) 0 9 opLamP3 57 = opLamProfileRow 3 57 := by
  cega

/-- The stored row `58` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row058 :
    slotLookup (224 * 1401) 0 9 opLamP3 58 = opLamProfileRow 3 58 := by
  cega

/-- The stored row `59` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row059 :
    slotLookup (224 * 1401) 0 9 opLamP3 59 = opLamProfileRow 3 59 := by
  cega

/-- The stored row `60` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row060 :
    slotLookup (224 * 1401) 0 9 opLamP3 60 = opLamProfileRow 3 60 := by
  cega

/-- The stored row `61` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row061 :
    slotLookup (224 * 1401) 0 9 opLamP3 61 = opLamProfileRow 3 61 := by
  cega

/-- The stored row `62` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row062 :
    slotLookup (224 * 1401) 0 9 opLamP3 62 = opLamProfileRow 3 62 := by
  cega

/-- The stored row `63` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row063 :
    slotLookup (224 * 1401) 0 9 opLamP3 63 = opLamProfileRow 3 63 := by
  cega

/-- The stored row `64` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row064 :
    slotLookup (224 * 1401) 0 9 opLamP3 64 = opLamProfileRow 3 64 := by
  cega

/-- The stored row `65` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row065 :
    slotLookup (224 * 1401) 0 9 opLamP3 65 = opLamProfileRow 3 65 := by
  cega

/-- The stored row `66` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row066 :
    slotLookup (224 * 1401) 0 9 opLamP3 66 = opLamProfileRow 3 66 := by
  cega

/-- The stored row `67` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row067 :
    slotLookup (224 * 1401) 0 9 opLamP3 67 = opLamProfileRow 3 67 := by
  cega

/-- The stored row `68` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row068 :
    slotLookup (224 * 1401) 0 9 opLamP3 68 = opLamProfileRow 3 68 := by
  cega

/-- The stored row `69` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row069 :
    slotLookup (224 * 1401) 0 9 opLamP3 69 = opLamProfileRow 3 69 := by
  cega

/-- The stored row `70` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row070 :
    slotLookup (224 * 1401) 0 9 opLamP3 70 = opLamProfileRow 3 70 := by
  cega

/-- The stored row `71` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row071 :
    slotLookup (224 * 1401) 0 9 opLamP3 71 = opLamProfileRow 3 71 := by
  cega

/-- The stored row `72` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row072 :
    slotLookup (224 * 1401) 0 9 opLamP3 72 = opLamProfileRow 3 72 := by
  cega

/-- The stored row `73` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row073 :
    slotLookup (224 * 1401) 0 9 opLamP3 73 = opLamProfileRow 3 73 := by
  cega

/-- The stored row `74` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row074 :
    slotLookup (224 * 1401) 0 9 opLamP3 74 = opLamProfileRow 3 74 := by
  cega

/-- The stored row `75` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row075 :
    slotLookup (224 * 1401) 0 9 opLamP3 75 = opLamProfileRow 3 75 := by
  cega

/-- The stored row `76` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row076 :
    slotLookup (224 * 1401) 0 9 opLamP3 76 = opLamProfileRow 3 76 := by
  cega

/-- The stored row `77` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row077 :
    slotLookup (224 * 1401) 0 9 opLamP3 77 = opLamProfileRow 3 77 := by
  cega

/-- The stored row `78` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row078 :
    slotLookup (224 * 1401) 0 9 opLamP3 78 = opLamProfileRow 3 78 := by
  cega

/-- The stored row `79` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row079 :
    slotLookup (224 * 1401) 0 9 opLamP3 79 = opLamProfileRow 3 79 := by
  cega

/-- The stored row `80` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row080 :
    slotLookup (224 * 1401) 0 9 opLamP3 80 = opLamProfileRow 3 80 := by
  cega

/-- The stored row `81` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row081 :
    slotLookup (224 * 1401) 0 9 opLamP3 81 = opLamProfileRow 3 81 := by
  cega

/-- The stored row `82` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row082 :
    slotLookup (224 * 1401) 0 9 opLamP3 82 = opLamProfileRow 3 82 := by
  cega

/-- The stored row `83` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row083 :
    slotLookup (224 * 1401) 0 9 opLamP3 83 = opLamProfileRow 3 83 := by
  cega

/-- The stored row `84` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row084 :
    slotLookup (224 * 1401) 0 9 opLamP3 84 = opLamProfileRow 3 84 := by
  cega

/-- The stored row `85` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row085 :
    slotLookup (224 * 1401) 0 9 opLamP3 85 = opLamProfileRow 3 85 := by
  cega

/-- The stored row `86` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row086 :
    slotLookup (224 * 1401) 0 9 opLamP3 86 = opLamProfileRow 3 86 := by
  cega

/-- The stored row `87` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row087 :
    slotLookup (224 * 1401) 0 9 opLamP3 87 = opLamProfileRow 3 87 := by
  cega

/-- The stored row `88` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row088 :
    slotLookup (224 * 1401) 0 9 opLamP3 88 = opLamProfileRow 3 88 := by
  cega

/-- The stored row `89` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row089 :
    slotLookup (224 * 1401) 0 9 opLamP3 89 = opLamProfileRow 3 89 := by
  cega

/-- The stored row `90` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row090 :
    slotLookup (224 * 1401) 0 9 opLamP3 90 = opLamProfileRow 3 90 := by
  cega

/-- The stored row `91` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row091 :
    slotLookup (224 * 1401) 0 9 opLamP3 91 = opLamProfileRow 3 91 := by
  cega

/-- The stored row `92` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row092 :
    slotLookup (224 * 1401) 0 9 opLamP3 92 = opLamProfileRow 3 92 := by
  cega

/-- The stored row `93` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row093 :
    slotLookup (224 * 1401) 0 9 opLamP3 93 = opLamProfileRow 3 93 := by
  cega

/-- The stored row `94` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row094 :
    slotLookup (224 * 1401) 0 9 opLamP3 94 = opLamProfileRow 3 94 := by
  cega

/-- The stored row `95` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row095 :
    slotLookup (224 * 1401) 0 9 opLamP3 95 = opLamProfileRow 3 95 := by
  cega

/-- The stored row `96` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row096 :
    slotLookup (224 * 1401) 0 9 opLamP3 96 = opLamProfileRow 3 96 := by
  cega

/-- The stored row `97` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row097 :
    slotLookup (224 * 1401) 0 9 opLamP3 97 = opLamProfileRow 3 97 := by
  cega

/-- The stored row `98` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row098 :
    slotLookup (224 * 1401) 0 9 opLamP3 98 = opLamProfileRow 3 98 := by
  cega

/-- The stored row `99` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row099 :
    slotLookup (224 * 1401) 0 9 opLamP3 99 = opLamProfileRow 3 99 := by
  cega

/-- The stored rows `50` to `99` of the family `3` of the profile are the rows of the
program. -/
theorem opLamP3_rows01 {l : ℕ} (h0 : 50 ≤ l) (h1 : l < 100) :
    slotLookup (224 * 1401) 0 9 opLamP3 l = opLamProfileRow 3 l := by
  interval_cases l
  exacts [opLamP3_row050, opLamP3_row051, opLamP3_row052, opLamP3_row053, opLamP3_row054,
    opLamP3_row055, opLamP3_row056, opLamP3_row057, opLamP3_row058, opLamP3_row059,
    opLamP3_row060, opLamP3_row061, opLamP3_row062, opLamP3_row063, opLamP3_row064,
    opLamP3_row065, opLamP3_row066, opLamP3_row067, opLamP3_row068, opLamP3_row069,
    opLamP3_row070, opLamP3_row071, opLamP3_row072, opLamP3_row073, opLamP3_row074,
    opLamP3_row075, opLamP3_row076, opLamP3_row077, opLamP3_row078, opLamP3_row079,
    opLamP3_row080, opLamP3_row081, opLamP3_row082, opLamP3_row083, opLamP3_row084,
    opLamP3_row085, opLamP3_row086, opLamP3_row087, opLamP3_row088, opLamP3_row089,
    opLamP3_row090, opLamP3_row091, opLamP3_row092, opLamP3_row093, opLamP3_row094,
    opLamP3_row095, opLamP3_row096, opLamP3_row097, opLamP3_row098, opLamP3_row099]

end NavierStokes.Nonuniqueness.Exact.November
