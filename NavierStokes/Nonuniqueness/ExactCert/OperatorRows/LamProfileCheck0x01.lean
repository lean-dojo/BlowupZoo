/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamProfile0

/-!
# The stored angular rows `50` to `99` of the family `0` of the profile

## Motivation

The literal `opLamP0` of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
was computed by compiled code. Are its rows `50` to `99` the rows of the program?

## The idea

The kernel computes each row `opLamProfileRow 0 l` from the table of central binomial
coefficients and compares it with the stored row, read by `slotLookup`. Each row is one
declaration, because the kernel keeps every value that it computes until the end of a
declaration.

## Main results

One example (the November data).

* `opLamP0_row050` to `opLamP0_row099`: one stored row each is the
  row of the program.
* `opLamP0_rows01`: the same for every row from `50` to `99`.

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

/-- The stored row `50` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row050 :
    slotLookup (224 * 1401) 0 9 opLamP0 50 = opLamProfileRow 0 50 := by
  cega

/-- The stored row `51` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row051 :
    slotLookup (224 * 1401) 0 9 opLamP0 51 = opLamProfileRow 0 51 := by
  cega

/-- The stored row `52` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row052 :
    slotLookup (224 * 1401) 0 9 opLamP0 52 = opLamProfileRow 0 52 := by
  cega

/-- The stored row `53` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row053 :
    slotLookup (224 * 1401) 0 9 opLamP0 53 = opLamProfileRow 0 53 := by
  cega

/-- The stored row `54` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row054 :
    slotLookup (224 * 1401) 0 9 opLamP0 54 = opLamProfileRow 0 54 := by
  cega

/-- The stored row `55` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row055 :
    slotLookup (224 * 1401) 0 9 opLamP0 55 = opLamProfileRow 0 55 := by
  cega

/-- The stored row `56` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row056 :
    slotLookup (224 * 1401) 0 9 opLamP0 56 = opLamProfileRow 0 56 := by
  cega

/-- The stored row `57` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row057 :
    slotLookup (224 * 1401) 0 9 opLamP0 57 = opLamProfileRow 0 57 := by
  cega

/-- The stored row `58` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row058 :
    slotLookup (224 * 1401) 0 9 opLamP0 58 = opLamProfileRow 0 58 := by
  cega

/-- The stored row `59` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row059 :
    slotLookup (224 * 1401) 0 9 opLamP0 59 = opLamProfileRow 0 59 := by
  cega

/-- The stored row `60` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row060 :
    slotLookup (224 * 1401) 0 9 opLamP0 60 = opLamProfileRow 0 60 := by
  cega

/-- The stored row `61` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row061 :
    slotLookup (224 * 1401) 0 9 opLamP0 61 = opLamProfileRow 0 61 := by
  cega

/-- The stored row `62` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row062 :
    slotLookup (224 * 1401) 0 9 opLamP0 62 = opLamProfileRow 0 62 := by
  cega

/-- The stored row `63` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row063 :
    slotLookup (224 * 1401) 0 9 opLamP0 63 = opLamProfileRow 0 63 := by
  cega

/-- The stored row `64` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row064 :
    slotLookup (224 * 1401) 0 9 opLamP0 64 = opLamProfileRow 0 64 := by
  cega

/-- The stored row `65` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row065 :
    slotLookup (224 * 1401) 0 9 opLamP0 65 = opLamProfileRow 0 65 := by
  cega

/-- The stored row `66` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row066 :
    slotLookup (224 * 1401) 0 9 opLamP0 66 = opLamProfileRow 0 66 := by
  cega

/-- The stored row `67` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row067 :
    slotLookup (224 * 1401) 0 9 opLamP0 67 = opLamProfileRow 0 67 := by
  cega

/-- The stored row `68` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row068 :
    slotLookup (224 * 1401) 0 9 opLamP0 68 = opLamProfileRow 0 68 := by
  cega

/-- The stored row `69` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row069 :
    slotLookup (224 * 1401) 0 9 opLamP0 69 = opLamProfileRow 0 69 := by
  cega

/-- The stored row `70` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row070 :
    slotLookup (224 * 1401) 0 9 opLamP0 70 = opLamProfileRow 0 70 := by
  cega

/-- The stored row `71` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row071 :
    slotLookup (224 * 1401) 0 9 opLamP0 71 = opLamProfileRow 0 71 := by
  cega

/-- The stored row `72` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row072 :
    slotLookup (224 * 1401) 0 9 opLamP0 72 = opLamProfileRow 0 72 := by
  cega

/-- The stored row `73` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row073 :
    slotLookup (224 * 1401) 0 9 opLamP0 73 = opLamProfileRow 0 73 := by
  cega

/-- The stored row `74` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row074 :
    slotLookup (224 * 1401) 0 9 opLamP0 74 = opLamProfileRow 0 74 := by
  cega

/-- The stored row `75` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row075 :
    slotLookup (224 * 1401) 0 9 opLamP0 75 = opLamProfileRow 0 75 := by
  cega

/-- The stored row `76` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row076 :
    slotLookup (224 * 1401) 0 9 opLamP0 76 = opLamProfileRow 0 76 := by
  cega

/-- The stored row `77` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row077 :
    slotLookup (224 * 1401) 0 9 opLamP0 77 = opLamProfileRow 0 77 := by
  cega

/-- The stored row `78` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row078 :
    slotLookup (224 * 1401) 0 9 opLamP0 78 = opLamProfileRow 0 78 := by
  cega

/-- The stored row `79` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row079 :
    slotLookup (224 * 1401) 0 9 opLamP0 79 = opLamProfileRow 0 79 := by
  cega

/-- The stored row `80` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row080 :
    slotLookup (224 * 1401) 0 9 opLamP0 80 = opLamProfileRow 0 80 := by
  cega

/-- The stored row `81` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row081 :
    slotLookup (224 * 1401) 0 9 opLamP0 81 = opLamProfileRow 0 81 := by
  cega

/-- The stored row `82` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row082 :
    slotLookup (224 * 1401) 0 9 opLamP0 82 = opLamProfileRow 0 82 := by
  cega

/-- The stored row `83` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row083 :
    slotLookup (224 * 1401) 0 9 opLamP0 83 = opLamProfileRow 0 83 := by
  cega

/-- The stored row `84` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row084 :
    slotLookup (224 * 1401) 0 9 opLamP0 84 = opLamProfileRow 0 84 := by
  cega

/-- The stored row `85` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row085 :
    slotLookup (224 * 1401) 0 9 opLamP0 85 = opLamProfileRow 0 85 := by
  cega

/-- The stored row `86` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row086 :
    slotLookup (224 * 1401) 0 9 opLamP0 86 = opLamProfileRow 0 86 := by
  cega

/-- The stored row `87` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row087 :
    slotLookup (224 * 1401) 0 9 opLamP0 87 = opLamProfileRow 0 87 := by
  cega

/-- The stored row `88` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row088 :
    slotLookup (224 * 1401) 0 9 opLamP0 88 = opLamProfileRow 0 88 := by
  cega

/-- The stored row `89` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row089 :
    slotLookup (224 * 1401) 0 9 opLamP0 89 = opLamProfileRow 0 89 := by
  cega

/-- The stored row `90` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row090 :
    slotLookup (224 * 1401) 0 9 opLamP0 90 = opLamProfileRow 0 90 := by
  cega

/-- The stored row `91` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row091 :
    slotLookup (224 * 1401) 0 9 opLamP0 91 = opLamProfileRow 0 91 := by
  cega

/-- The stored row `92` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row092 :
    slotLookup (224 * 1401) 0 9 opLamP0 92 = opLamProfileRow 0 92 := by
  cega

/-- The stored row `93` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row093 :
    slotLookup (224 * 1401) 0 9 opLamP0 93 = opLamProfileRow 0 93 := by
  cega

/-- The stored row `94` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row094 :
    slotLookup (224 * 1401) 0 9 opLamP0 94 = opLamProfileRow 0 94 := by
  cega

/-- The stored row `95` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row095 :
    slotLookup (224 * 1401) 0 9 opLamP0 95 = opLamProfileRow 0 95 := by
  cega

/-- The stored row `96` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row096 :
    slotLookup (224 * 1401) 0 9 opLamP0 96 = opLamProfileRow 0 96 := by
  cega

/-- The stored row `97` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row097 :
    slotLookup (224 * 1401) 0 9 opLamP0 97 = opLamProfileRow 0 97 := by
  cega

/-- The stored row `98` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row098 :
    slotLookup (224 * 1401) 0 9 opLamP0 98 = opLamProfileRow 0 98 := by
  cega

/-- The stored row `99` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row099 :
    slotLookup (224 * 1401) 0 9 opLamP0 99 = opLamProfileRow 0 99 := by
  cega

/-- The stored rows `50` to `99` of the family `0` of the profile are the rows of the
program. -/
theorem opLamP0_rows01 {l : ℕ} (h0 : 50 ≤ l) (h1 : l < 100) :
    slotLookup (224 * 1401) 0 9 opLamP0 l = opLamProfileRow 0 l := by
  interval_cases l
  exacts [opLamP0_row050, opLamP0_row051, opLamP0_row052, opLamP0_row053, opLamP0_row054,
    opLamP0_row055, opLamP0_row056, opLamP0_row057, opLamP0_row058, opLamP0_row059,
    opLamP0_row060, opLamP0_row061, opLamP0_row062, opLamP0_row063, opLamP0_row064,
    opLamP0_row065, opLamP0_row066, opLamP0_row067, opLamP0_row068, opLamP0_row069,
    opLamP0_row070, opLamP0_row071, opLamP0_row072, opLamP0_row073, opLamP0_row074,
    opLamP0_row075, opLamP0_row076, opLamP0_row077, opLamP0_row078, opLamP0_row079,
    opLamP0_row080, opLamP0_row081, opLamP0_row082, opLamP0_row083, opLamP0_row084,
    opLamP0_row085, opLamP0_row086, opLamP0_row087, opLamP0_row088, opLamP0_row089,
    opLamP0_row090, opLamP0_row091, opLamP0_row092, opLamP0_row093, opLamP0_row094,
    opLamP0_row095, opLamP0_row096, opLamP0_row097, opLamP0_row098, opLamP0_row099]

end NavierStokes.Nonuniqueness.Exact.November
