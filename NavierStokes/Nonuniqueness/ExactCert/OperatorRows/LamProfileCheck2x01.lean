/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamProfile2

/-!
# The stored angular rows `50` to `99` of the family `2` of the profile

## Motivation

The literal `opLamP2` of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
was computed by compiled code. Are its rows `50` to `99` the rows of the program?

## The idea

The kernel computes each row `opLamProfileRow 2 l` from the table of central binomial
coefficients and compares it with the stored row, read by `slotLookup`. Each row is one
declaration, because the kernel keeps every value that it computes until the end of a
declaration.

## Main results

One example (the November data).

* `opLamP2_row050` to `opLamP2_row099`: one stored row each is the
  row of the program.
* `opLamP2_rows01`: the same for every row from `50` to `99`.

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

/-- The stored row `50` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row050 :
    slotLookup (224 * 1401) 0 9 opLamP2 50 = opLamProfileRow 2 50 := by
  cega

/-- The stored row `51` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row051 :
    slotLookup (224 * 1401) 0 9 opLamP2 51 = opLamProfileRow 2 51 := by
  cega

/-- The stored row `52` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row052 :
    slotLookup (224 * 1401) 0 9 opLamP2 52 = opLamProfileRow 2 52 := by
  cega

/-- The stored row `53` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row053 :
    slotLookup (224 * 1401) 0 9 opLamP2 53 = opLamProfileRow 2 53 := by
  cega

/-- The stored row `54` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row054 :
    slotLookup (224 * 1401) 0 9 opLamP2 54 = opLamProfileRow 2 54 := by
  cega

/-- The stored row `55` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row055 :
    slotLookup (224 * 1401) 0 9 opLamP2 55 = opLamProfileRow 2 55 := by
  cega

/-- The stored row `56` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row056 :
    slotLookup (224 * 1401) 0 9 opLamP2 56 = opLamProfileRow 2 56 := by
  cega

/-- The stored row `57` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row057 :
    slotLookup (224 * 1401) 0 9 opLamP2 57 = opLamProfileRow 2 57 := by
  cega

/-- The stored row `58` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row058 :
    slotLookup (224 * 1401) 0 9 opLamP2 58 = opLamProfileRow 2 58 := by
  cega

/-- The stored row `59` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row059 :
    slotLookup (224 * 1401) 0 9 opLamP2 59 = opLamProfileRow 2 59 := by
  cega

/-- The stored row `60` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row060 :
    slotLookup (224 * 1401) 0 9 opLamP2 60 = opLamProfileRow 2 60 := by
  cega

/-- The stored row `61` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row061 :
    slotLookup (224 * 1401) 0 9 opLamP2 61 = opLamProfileRow 2 61 := by
  cega

/-- The stored row `62` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row062 :
    slotLookup (224 * 1401) 0 9 opLamP2 62 = opLamProfileRow 2 62 := by
  cega

/-- The stored row `63` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row063 :
    slotLookup (224 * 1401) 0 9 opLamP2 63 = opLamProfileRow 2 63 := by
  cega

/-- The stored row `64` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row064 :
    slotLookup (224 * 1401) 0 9 opLamP2 64 = opLamProfileRow 2 64 := by
  cega

/-- The stored row `65` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row065 :
    slotLookup (224 * 1401) 0 9 opLamP2 65 = opLamProfileRow 2 65 := by
  cega

/-- The stored row `66` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row066 :
    slotLookup (224 * 1401) 0 9 opLamP2 66 = opLamProfileRow 2 66 := by
  cega

/-- The stored row `67` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row067 :
    slotLookup (224 * 1401) 0 9 opLamP2 67 = opLamProfileRow 2 67 := by
  cega

/-- The stored row `68` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row068 :
    slotLookup (224 * 1401) 0 9 opLamP2 68 = opLamProfileRow 2 68 := by
  cega

/-- The stored row `69` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row069 :
    slotLookup (224 * 1401) 0 9 opLamP2 69 = opLamProfileRow 2 69 := by
  cega

/-- The stored row `70` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row070 :
    slotLookup (224 * 1401) 0 9 opLamP2 70 = opLamProfileRow 2 70 := by
  cega

/-- The stored row `71` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row071 :
    slotLookup (224 * 1401) 0 9 opLamP2 71 = opLamProfileRow 2 71 := by
  cega

/-- The stored row `72` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row072 :
    slotLookup (224 * 1401) 0 9 opLamP2 72 = opLamProfileRow 2 72 := by
  cega

/-- The stored row `73` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row073 :
    slotLookup (224 * 1401) 0 9 opLamP2 73 = opLamProfileRow 2 73 := by
  cega

/-- The stored row `74` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row074 :
    slotLookup (224 * 1401) 0 9 opLamP2 74 = opLamProfileRow 2 74 := by
  cega

/-- The stored row `75` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row075 :
    slotLookup (224 * 1401) 0 9 opLamP2 75 = opLamProfileRow 2 75 := by
  cega

/-- The stored row `76` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row076 :
    slotLookup (224 * 1401) 0 9 opLamP2 76 = opLamProfileRow 2 76 := by
  cega

/-- The stored row `77` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row077 :
    slotLookup (224 * 1401) 0 9 opLamP2 77 = opLamProfileRow 2 77 := by
  cega

/-- The stored row `78` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row078 :
    slotLookup (224 * 1401) 0 9 opLamP2 78 = opLamProfileRow 2 78 := by
  cega

/-- The stored row `79` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row079 :
    slotLookup (224 * 1401) 0 9 opLamP2 79 = opLamProfileRow 2 79 := by
  cega

/-- The stored row `80` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row080 :
    slotLookup (224 * 1401) 0 9 opLamP2 80 = opLamProfileRow 2 80 := by
  cega

/-- The stored row `81` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row081 :
    slotLookup (224 * 1401) 0 9 opLamP2 81 = opLamProfileRow 2 81 := by
  cega

/-- The stored row `82` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row082 :
    slotLookup (224 * 1401) 0 9 opLamP2 82 = opLamProfileRow 2 82 := by
  cega

/-- The stored row `83` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row083 :
    slotLookup (224 * 1401) 0 9 opLamP2 83 = opLamProfileRow 2 83 := by
  cega

/-- The stored row `84` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row084 :
    slotLookup (224 * 1401) 0 9 opLamP2 84 = opLamProfileRow 2 84 := by
  cega

/-- The stored row `85` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row085 :
    slotLookup (224 * 1401) 0 9 opLamP2 85 = opLamProfileRow 2 85 := by
  cega

/-- The stored row `86` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row086 :
    slotLookup (224 * 1401) 0 9 opLamP2 86 = opLamProfileRow 2 86 := by
  cega

/-- The stored row `87` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row087 :
    slotLookup (224 * 1401) 0 9 opLamP2 87 = opLamProfileRow 2 87 := by
  cega

/-- The stored row `88` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row088 :
    slotLookup (224 * 1401) 0 9 opLamP2 88 = opLamProfileRow 2 88 := by
  cega

/-- The stored row `89` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row089 :
    slotLookup (224 * 1401) 0 9 opLamP2 89 = opLamProfileRow 2 89 := by
  cega

/-- The stored row `90` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row090 :
    slotLookup (224 * 1401) 0 9 opLamP2 90 = opLamProfileRow 2 90 := by
  cega

/-- The stored row `91` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row091 :
    slotLookup (224 * 1401) 0 9 opLamP2 91 = opLamProfileRow 2 91 := by
  cega

/-- The stored row `92` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row092 :
    slotLookup (224 * 1401) 0 9 opLamP2 92 = opLamProfileRow 2 92 := by
  cega

/-- The stored row `93` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row093 :
    slotLookup (224 * 1401) 0 9 opLamP2 93 = opLamProfileRow 2 93 := by
  cega

/-- The stored row `94` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row094 :
    slotLookup (224 * 1401) 0 9 opLamP2 94 = opLamProfileRow 2 94 := by
  cega

/-- The stored row `95` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row095 :
    slotLookup (224 * 1401) 0 9 opLamP2 95 = opLamProfileRow 2 95 := by
  cega

/-- The stored row `96` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row096 :
    slotLookup (224 * 1401) 0 9 opLamP2 96 = opLamProfileRow 2 96 := by
  cega

/-- The stored row `97` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row097 :
    slotLookup (224 * 1401) 0 9 opLamP2 97 = opLamProfileRow 2 97 := by
  cega

/-- The stored row `98` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row098 :
    slotLookup (224 * 1401) 0 9 opLamP2 98 = opLamProfileRow 2 98 := by
  cega

/-- The stored row `99` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row099 :
    slotLookup (224 * 1401) 0 9 opLamP2 99 = opLamProfileRow 2 99 := by
  cega

/-- The stored rows `50` to `99` of the family `2` of the profile are the rows of the
program. -/
theorem opLamP2_rows01 {l : ℕ} (h0 : 50 ≤ l) (h1 : l < 100) :
    slotLookup (224 * 1401) 0 9 opLamP2 l = opLamProfileRow 2 l := by
  interval_cases l
  exacts [opLamP2_row050, opLamP2_row051, opLamP2_row052, opLamP2_row053, opLamP2_row054,
    opLamP2_row055, opLamP2_row056, opLamP2_row057, opLamP2_row058, opLamP2_row059,
    opLamP2_row060, opLamP2_row061, opLamP2_row062, opLamP2_row063, opLamP2_row064,
    opLamP2_row065, opLamP2_row066, opLamP2_row067, opLamP2_row068, opLamP2_row069,
    opLamP2_row070, opLamP2_row071, opLamP2_row072, opLamP2_row073, opLamP2_row074,
    opLamP2_row075, opLamP2_row076, opLamP2_row077, opLamP2_row078, opLamP2_row079,
    opLamP2_row080, opLamP2_row081, opLamP2_row082, opLamP2_row083, opLamP2_row084,
    opLamP2_row085, opLamP2_row086, opLamP2_row087, opLamP2_row088, opLamP2_row089,
    opLamP2_row090, opLamP2_row091, opLamP2_row092, opLamP2_row093, opLamP2_row094,
    opLamP2_row095, opLamP2_row096, opLamP2_row097, opLamP2_row098, opLamP2_row099]

end NavierStokes.Nonuniqueness.Exact.November
