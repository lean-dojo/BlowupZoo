/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamProfile1

/-!
# The stored angular rows `50` to `99` of the family `1` of the profile

## Motivation

The literal `opLamP1` of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
was computed by compiled code. Are its rows `50` to `99` the rows of the program?

## The idea

The kernel computes each row `opLamProfileRow 1 l` from the table of central binomial
coefficients and compares it with the stored row, read by `slotLookup`. Each row is one
declaration, because the kernel keeps every value that it computes until the end of a
declaration.

## Main results

One example (the November data).

* `opLamP1_row050` to `opLamP1_row099`: one stored row each is the
  row of the program.
* `opLamP1_rows01`: the same for every row from `50` to `99`.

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

/-- The stored row `50` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row050 :
    slotLookup (224 * 1401) 0 9 opLamP1 50 = opLamProfileRow 1 50 := by
  cega

/-- The stored row `51` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row051 :
    slotLookup (224 * 1401) 0 9 opLamP1 51 = opLamProfileRow 1 51 := by
  cega

/-- The stored row `52` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row052 :
    slotLookup (224 * 1401) 0 9 opLamP1 52 = opLamProfileRow 1 52 := by
  cega

/-- The stored row `53` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row053 :
    slotLookup (224 * 1401) 0 9 opLamP1 53 = opLamProfileRow 1 53 := by
  cega

/-- The stored row `54` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row054 :
    slotLookup (224 * 1401) 0 9 opLamP1 54 = opLamProfileRow 1 54 := by
  cega

/-- The stored row `55` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row055 :
    slotLookup (224 * 1401) 0 9 opLamP1 55 = opLamProfileRow 1 55 := by
  cega

/-- The stored row `56` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row056 :
    slotLookup (224 * 1401) 0 9 opLamP1 56 = opLamProfileRow 1 56 := by
  cega

/-- The stored row `57` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row057 :
    slotLookup (224 * 1401) 0 9 opLamP1 57 = opLamProfileRow 1 57 := by
  cega

/-- The stored row `58` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row058 :
    slotLookup (224 * 1401) 0 9 opLamP1 58 = opLamProfileRow 1 58 := by
  cega

/-- The stored row `59` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row059 :
    slotLookup (224 * 1401) 0 9 opLamP1 59 = opLamProfileRow 1 59 := by
  cega

/-- The stored row `60` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row060 :
    slotLookup (224 * 1401) 0 9 opLamP1 60 = opLamProfileRow 1 60 := by
  cega

/-- The stored row `61` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row061 :
    slotLookup (224 * 1401) 0 9 opLamP1 61 = opLamProfileRow 1 61 := by
  cega

/-- The stored row `62` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row062 :
    slotLookup (224 * 1401) 0 9 opLamP1 62 = opLamProfileRow 1 62 := by
  cega

/-- The stored row `63` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row063 :
    slotLookup (224 * 1401) 0 9 opLamP1 63 = opLamProfileRow 1 63 := by
  cega

/-- The stored row `64` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row064 :
    slotLookup (224 * 1401) 0 9 opLamP1 64 = opLamProfileRow 1 64 := by
  cega

/-- The stored row `65` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row065 :
    slotLookup (224 * 1401) 0 9 opLamP1 65 = opLamProfileRow 1 65 := by
  cega

/-- The stored row `66` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row066 :
    slotLookup (224 * 1401) 0 9 opLamP1 66 = opLamProfileRow 1 66 := by
  cega

/-- The stored row `67` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row067 :
    slotLookup (224 * 1401) 0 9 opLamP1 67 = opLamProfileRow 1 67 := by
  cega

/-- The stored row `68` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row068 :
    slotLookup (224 * 1401) 0 9 opLamP1 68 = opLamProfileRow 1 68 := by
  cega

/-- The stored row `69` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row069 :
    slotLookup (224 * 1401) 0 9 opLamP1 69 = opLamProfileRow 1 69 := by
  cega

/-- The stored row `70` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row070 :
    slotLookup (224 * 1401) 0 9 opLamP1 70 = opLamProfileRow 1 70 := by
  cega

/-- The stored row `71` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row071 :
    slotLookup (224 * 1401) 0 9 opLamP1 71 = opLamProfileRow 1 71 := by
  cega

/-- The stored row `72` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row072 :
    slotLookup (224 * 1401) 0 9 opLamP1 72 = opLamProfileRow 1 72 := by
  cega

/-- The stored row `73` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row073 :
    slotLookup (224 * 1401) 0 9 opLamP1 73 = opLamProfileRow 1 73 := by
  cega

/-- The stored row `74` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row074 :
    slotLookup (224 * 1401) 0 9 opLamP1 74 = opLamProfileRow 1 74 := by
  cega

/-- The stored row `75` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row075 :
    slotLookup (224 * 1401) 0 9 opLamP1 75 = opLamProfileRow 1 75 := by
  cega

/-- The stored row `76` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row076 :
    slotLookup (224 * 1401) 0 9 opLamP1 76 = opLamProfileRow 1 76 := by
  cega

/-- The stored row `77` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row077 :
    slotLookup (224 * 1401) 0 9 opLamP1 77 = opLamProfileRow 1 77 := by
  cega

/-- The stored row `78` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row078 :
    slotLookup (224 * 1401) 0 9 opLamP1 78 = opLamProfileRow 1 78 := by
  cega

/-- The stored row `79` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row079 :
    slotLookup (224 * 1401) 0 9 opLamP1 79 = opLamProfileRow 1 79 := by
  cega

/-- The stored row `80` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row080 :
    slotLookup (224 * 1401) 0 9 opLamP1 80 = opLamProfileRow 1 80 := by
  cega

/-- The stored row `81` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row081 :
    slotLookup (224 * 1401) 0 9 opLamP1 81 = opLamProfileRow 1 81 := by
  cega

/-- The stored row `82` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row082 :
    slotLookup (224 * 1401) 0 9 opLamP1 82 = opLamProfileRow 1 82 := by
  cega

/-- The stored row `83` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row083 :
    slotLookup (224 * 1401) 0 9 opLamP1 83 = opLamProfileRow 1 83 := by
  cega

/-- The stored row `84` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row084 :
    slotLookup (224 * 1401) 0 9 opLamP1 84 = opLamProfileRow 1 84 := by
  cega

/-- The stored row `85` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row085 :
    slotLookup (224 * 1401) 0 9 opLamP1 85 = opLamProfileRow 1 85 := by
  cega

/-- The stored row `86` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row086 :
    slotLookup (224 * 1401) 0 9 opLamP1 86 = opLamProfileRow 1 86 := by
  cega

/-- The stored row `87` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row087 :
    slotLookup (224 * 1401) 0 9 opLamP1 87 = opLamProfileRow 1 87 := by
  cega

/-- The stored row `88` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row088 :
    slotLookup (224 * 1401) 0 9 opLamP1 88 = opLamProfileRow 1 88 := by
  cega

/-- The stored row `89` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row089 :
    slotLookup (224 * 1401) 0 9 opLamP1 89 = opLamProfileRow 1 89 := by
  cega

/-- The stored row `90` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row090 :
    slotLookup (224 * 1401) 0 9 opLamP1 90 = opLamProfileRow 1 90 := by
  cega

/-- The stored row `91` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row091 :
    slotLookup (224 * 1401) 0 9 opLamP1 91 = opLamProfileRow 1 91 := by
  cega

/-- The stored row `92` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row092 :
    slotLookup (224 * 1401) 0 9 opLamP1 92 = opLamProfileRow 1 92 := by
  cega

/-- The stored row `93` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row093 :
    slotLookup (224 * 1401) 0 9 opLamP1 93 = opLamProfileRow 1 93 := by
  cega

/-- The stored row `94` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row094 :
    slotLookup (224 * 1401) 0 9 opLamP1 94 = opLamProfileRow 1 94 := by
  cega

/-- The stored row `95` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row095 :
    slotLookup (224 * 1401) 0 9 opLamP1 95 = opLamProfileRow 1 95 := by
  cega

/-- The stored row `96` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row096 :
    slotLookup (224 * 1401) 0 9 opLamP1 96 = opLamProfileRow 1 96 := by
  cega

/-- The stored row `97` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row097 :
    slotLookup (224 * 1401) 0 9 opLamP1 97 = opLamProfileRow 1 97 := by
  cega

/-- The stored row `98` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row098 :
    slotLookup (224 * 1401) 0 9 opLamP1 98 = opLamProfileRow 1 98 := by
  cega

/-- The stored row `99` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row099 :
    slotLookup (224 * 1401) 0 9 opLamP1 99 = opLamProfileRow 1 99 := by
  cega

/-- The stored rows `50` to `99` of the family `1` of the profile are the rows of the
program. -/
theorem opLamP1_rows01 {l : ℕ} (h0 : 50 ≤ l) (h1 : l < 100) :
    slotLookup (224 * 1401) 0 9 opLamP1 l = opLamProfileRow 1 l := by
  interval_cases l
  exacts [opLamP1_row050, opLamP1_row051, opLamP1_row052, opLamP1_row053, opLamP1_row054,
    opLamP1_row055, opLamP1_row056, opLamP1_row057, opLamP1_row058, opLamP1_row059,
    opLamP1_row060, opLamP1_row061, opLamP1_row062, opLamP1_row063, opLamP1_row064,
    opLamP1_row065, opLamP1_row066, opLamP1_row067, opLamP1_row068, opLamP1_row069,
    opLamP1_row070, opLamP1_row071, opLamP1_row072, opLamP1_row073, opLamP1_row074,
    opLamP1_row075, opLamP1_row076, opLamP1_row077, opLamP1_row078, opLamP1_row079,
    opLamP1_row080, opLamP1_row081, opLamP1_row082, opLamP1_row083, opLamP1_row084,
    opLamP1_row085, opLamP1_row086, opLamP1_row087, opLamP1_row088, opLamP1_row089,
    opLamP1_row090, opLamP1_row091, opLamP1_row092, opLamP1_row093, opLamP1_row094,
    opLamP1_row095, opLamP1_row096, opLamP1_row097, opLamP1_row098, opLamP1_row099]

end NavierStokes.Nonuniqueness.Exact.November
