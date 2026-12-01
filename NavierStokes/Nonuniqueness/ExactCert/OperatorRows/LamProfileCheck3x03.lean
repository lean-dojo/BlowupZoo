/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamProfile3

/-!
# The stored angular rows `150` to `199` of the family `3` of the profile

## Motivation

The literal `opLamP3` of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
was computed by compiled code. Are its rows `150` to `199` the rows of the program?

## The idea

The kernel computes each row `opLamProfileRow 3 l` from the table of central binomial
coefficients and compares it with the stored row, read by `slotLookup`. Each row is one
declaration, because the kernel keeps every value that it computes until the end of a
declaration.

## Main results

One example (the November data).

* `opLamP3_row150` to `opLamP3_row199`: one stored row each is the
  row of the program.
* `opLamP3_rows03`: the same for every row from `150` to `199`.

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

/-- The stored row `150` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row150 :
    slotLookup (224 * 1401) 0 9 opLamP3 150 = opLamProfileRow 3 150 := by
  cega

/-- The stored row `151` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row151 :
    slotLookup (224 * 1401) 0 9 opLamP3 151 = opLamProfileRow 3 151 := by
  cega

/-- The stored row `152` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row152 :
    slotLookup (224 * 1401) 0 9 opLamP3 152 = opLamProfileRow 3 152 := by
  cega

/-- The stored row `153` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row153 :
    slotLookup (224 * 1401) 0 9 opLamP3 153 = opLamProfileRow 3 153 := by
  cega

/-- The stored row `154` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row154 :
    slotLookup (224 * 1401) 0 9 opLamP3 154 = opLamProfileRow 3 154 := by
  cega

/-- The stored row `155` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row155 :
    slotLookup (224 * 1401) 0 9 opLamP3 155 = opLamProfileRow 3 155 := by
  cega

/-- The stored row `156` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row156 :
    slotLookup (224 * 1401) 0 9 opLamP3 156 = opLamProfileRow 3 156 := by
  cega

/-- The stored row `157` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row157 :
    slotLookup (224 * 1401) 0 9 opLamP3 157 = opLamProfileRow 3 157 := by
  cega

/-- The stored row `158` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row158 :
    slotLookup (224 * 1401) 0 9 opLamP3 158 = opLamProfileRow 3 158 := by
  cega

/-- The stored row `159` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row159 :
    slotLookup (224 * 1401) 0 9 opLamP3 159 = opLamProfileRow 3 159 := by
  cega

/-- The stored row `160` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row160 :
    slotLookup (224 * 1401) 0 9 opLamP3 160 = opLamProfileRow 3 160 := by
  cega

/-- The stored row `161` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row161 :
    slotLookup (224 * 1401) 0 9 opLamP3 161 = opLamProfileRow 3 161 := by
  cega

/-- The stored row `162` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row162 :
    slotLookup (224 * 1401) 0 9 opLamP3 162 = opLamProfileRow 3 162 := by
  cega

/-- The stored row `163` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row163 :
    slotLookup (224 * 1401) 0 9 opLamP3 163 = opLamProfileRow 3 163 := by
  cega

/-- The stored row `164` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row164 :
    slotLookup (224 * 1401) 0 9 opLamP3 164 = opLamProfileRow 3 164 := by
  cega

/-- The stored row `165` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row165 :
    slotLookup (224 * 1401) 0 9 opLamP3 165 = opLamProfileRow 3 165 := by
  cega

/-- The stored row `166` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row166 :
    slotLookup (224 * 1401) 0 9 opLamP3 166 = opLamProfileRow 3 166 := by
  cega

/-- The stored row `167` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row167 :
    slotLookup (224 * 1401) 0 9 opLamP3 167 = opLamProfileRow 3 167 := by
  cega

/-- The stored row `168` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row168 :
    slotLookup (224 * 1401) 0 9 opLamP3 168 = opLamProfileRow 3 168 := by
  cega

/-- The stored row `169` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row169 :
    slotLookup (224 * 1401) 0 9 opLamP3 169 = opLamProfileRow 3 169 := by
  cega

/-- The stored row `170` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row170 :
    slotLookup (224 * 1401) 0 9 opLamP3 170 = opLamProfileRow 3 170 := by
  cega

/-- The stored row `171` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row171 :
    slotLookup (224 * 1401) 0 9 opLamP3 171 = opLamProfileRow 3 171 := by
  cega

/-- The stored row `172` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row172 :
    slotLookup (224 * 1401) 0 9 opLamP3 172 = opLamProfileRow 3 172 := by
  cega

/-- The stored row `173` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row173 :
    slotLookup (224 * 1401) 0 9 opLamP3 173 = opLamProfileRow 3 173 := by
  cega

/-- The stored row `174` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row174 :
    slotLookup (224 * 1401) 0 9 opLamP3 174 = opLamProfileRow 3 174 := by
  cega

/-- The stored row `175` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row175 :
    slotLookup (224 * 1401) 0 9 opLamP3 175 = opLamProfileRow 3 175 := by
  cega

/-- The stored row `176` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row176 :
    slotLookup (224 * 1401) 0 9 opLamP3 176 = opLamProfileRow 3 176 := by
  cega

/-- The stored row `177` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row177 :
    slotLookup (224 * 1401) 0 9 opLamP3 177 = opLamProfileRow 3 177 := by
  cega

/-- The stored row `178` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row178 :
    slotLookup (224 * 1401) 0 9 opLamP3 178 = opLamProfileRow 3 178 := by
  cega

/-- The stored row `179` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row179 :
    slotLookup (224 * 1401) 0 9 opLamP3 179 = opLamProfileRow 3 179 := by
  cega

/-- The stored row `180` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row180 :
    slotLookup (224 * 1401) 0 9 opLamP3 180 = opLamProfileRow 3 180 := by
  cega

/-- The stored row `181` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row181 :
    slotLookup (224 * 1401) 0 9 opLamP3 181 = opLamProfileRow 3 181 := by
  cega

/-- The stored row `182` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row182 :
    slotLookup (224 * 1401) 0 9 opLamP3 182 = opLamProfileRow 3 182 := by
  cega

/-- The stored row `183` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row183 :
    slotLookup (224 * 1401) 0 9 opLamP3 183 = opLamProfileRow 3 183 := by
  cega

/-- The stored row `184` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row184 :
    slotLookup (224 * 1401) 0 9 opLamP3 184 = opLamProfileRow 3 184 := by
  cega

/-- The stored row `185` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row185 :
    slotLookup (224 * 1401) 0 9 opLamP3 185 = opLamProfileRow 3 185 := by
  cega

/-- The stored row `186` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row186 :
    slotLookup (224 * 1401) 0 9 opLamP3 186 = opLamProfileRow 3 186 := by
  cega

/-- The stored row `187` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row187 :
    slotLookup (224 * 1401) 0 9 opLamP3 187 = opLamProfileRow 3 187 := by
  cega

/-- The stored row `188` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row188 :
    slotLookup (224 * 1401) 0 9 opLamP3 188 = opLamProfileRow 3 188 := by
  cega

/-- The stored row `189` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row189 :
    slotLookup (224 * 1401) 0 9 opLamP3 189 = opLamProfileRow 3 189 := by
  cega

/-- The stored row `190` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row190 :
    slotLookup (224 * 1401) 0 9 opLamP3 190 = opLamProfileRow 3 190 := by
  cega

/-- The stored row `191` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row191 :
    slotLookup (224 * 1401) 0 9 opLamP3 191 = opLamProfileRow 3 191 := by
  cega

/-- The stored row `192` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row192 :
    slotLookup (224 * 1401) 0 9 opLamP3 192 = opLamProfileRow 3 192 := by
  cega

/-- The stored row `193` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row193 :
    slotLookup (224 * 1401) 0 9 opLamP3 193 = opLamProfileRow 3 193 := by
  cega

/-- The stored row `194` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row194 :
    slotLookup (224 * 1401) 0 9 opLamP3 194 = opLamProfileRow 3 194 := by
  cega

/-- The stored row `195` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row195 :
    slotLookup (224 * 1401) 0 9 opLamP3 195 = opLamProfileRow 3 195 := by
  cega

/-- The stored row `196` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row196 :
    slotLookup (224 * 1401) 0 9 opLamP3 196 = opLamProfileRow 3 196 := by
  cega

/-- The stored row `197` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row197 :
    slotLookup (224 * 1401) 0 9 opLamP3 197 = opLamProfileRow 3 197 := by
  cega

/-- The stored row `198` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row198 :
    slotLookup (224 * 1401) 0 9 opLamP3 198 = opLamProfileRow 3 198 := by
  cega

/-- The stored row `199` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row199 :
    slotLookup (224 * 1401) 0 9 opLamP3 199 = opLamProfileRow 3 199 := by
  cega

/-- The stored rows `150` to `199` of the family `3` of the profile are the rows of the
program. -/
theorem opLamP3_rows03 {l : ℕ} (h0 : 150 ≤ l) (h1 : l < 200) :
    slotLookup (224 * 1401) 0 9 opLamP3 l = opLamProfileRow 3 l := by
  interval_cases l
  exacts [opLamP3_row150, opLamP3_row151, opLamP3_row152, opLamP3_row153, opLamP3_row154,
    opLamP3_row155, opLamP3_row156, opLamP3_row157, opLamP3_row158, opLamP3_row159,
    opLamP3_row160, opLamP3_row161, opLamP3_row162, opLamP3_row163, opLamP3_row164,
    opLamP3_row165, opLamP3_row166, opLamP3_row167, opLamP3_row168, opLamP3_row169,
    opLamP3_row170, opLamP3_row171, opLamP3_row172, opLamP3_row173, opLamP3_row174,
    opLamP3_row175, opLamP3_row176, opLamP3_row177, opLamP3_row178, opLamP3_row179,
    opLamP3_row180, opLamP3_row181, opLamP3_row182, opLamP3_row183, opLamP3_row184,
    opLamP3_row185, opLamP3_row186, opLamP3_row187, opLamP3_row188, opLamP3_row189,
    opLamP3_row190, opLamP3_row191, opLamP3_row192, opLamP3_row193, opLamP3_row194,
    opLamP3_row195, opLamP3_row196, opLamP3_row197, opLamP3_row198, opLamP3_row199]

end NavierStokes.Nonuniqueness.Exact.November
