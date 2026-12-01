/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamProfile0

/-!
# The stored angular rows `150` to `199` of the family `0` of the profile

## Motivation

The literal `opLamP0` of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
was computed by compiled code. Are its rows `150` to `199` the rows of the program?

## The idea

The kernel computes each row `opLamProfileRow 0 l` from the table of central binomial
coefficients and compares it with the stored row, read by `slotLookup`. Each row is one
declaration, because the kernel keeps every value that it computes until the end of a
declaration.

## Main results

One example (the November data).

* `opLamP0_row150` to `opLamP0_row199`: one stored row each is the
  row of the program.
* `opLamP0_rows03`: the same for every row from `150` to `199`.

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

/-- The stored row `150` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row150 :
    slotLookup (224 * 1401) 0 9 opLamP0 150 = opLamProfileRow 0 150 := by
  cega

/-- The stored row `151` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row151 :
    slotLookup (224 * 1401) 0 9 opLamP0 151 = opLamProfileRow 0 151 := by
  cega

/-- The stored row `152` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row152 :
    slotLookup (224 * 1401) 0 9 opLamP0 152 = opLamProfileRow 0 152 := by
  cega

/-- The stored row `153` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row153 :
    slotLookup (224 * 1401) 0 9 opLamP0 153 = opLamProfileRow 0 153 := by
  cega

/-- The stored row `154` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row154 :
    slotLookup (224 * 1401) 0 9 opLamP0 154 = opLamProfileRow 0 154 := by
  cega

/-- The stored row `155` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row155 :
    slotLookup (224 * 1401) 0 9 opLamP0 155 = opLamProfileRow 0 155 := by
  cega

/-- The stored row `156` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row156 :
    slotLookup (224 * 1401) 0 9 opLamP0 156 = opLamProfileRow 0 156 := by
  cega

/-- The stored row `157` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row157 :
    slotLookup (224 * 1401) 0 9 opLamP0 157 = opLamProfileRow 0 157 := by
  cega

/-- The stored row `158` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row158 :
    slotLookup (224 * 1401) 0 9 opLamP0 158 = opLamProfileRow 0 158 := by
  cega

/-- The stored row `159` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row159 :
    slotLookup (224 * 1401) 0 9 opLamP0 159 = opLamProfileRow 0 159 := by
  cega

/-- The stored row `160` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row160 :
    slotLookup (224 * 1401) 0 9 opLamP0 160 = opLamProfileRow 0 160 := by
  cega

/-- The stored row `161` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row161 :
    slotLookup (224 * 1401) 0 9 opLamP0 161 = opLamProfileRow 0 161 := by
  cega

/-- The stored row `162` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row162 :
    slotLookup (224 * 1401) 0 9 opLamP0 162 = opLamProfileRow 0 162 := by
  cega

/-- The stored row `163` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row163 :
    slotLookup (224 * 1401) 0 9 opLamP0 163 = opLamProfileRow 0 163 := by
  cega

/-- The stored row `164` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row164 :
    slotLookup (224 * 1401) 0 9 opLamP0 164 = opLamProfileRow 0 164 := by
  cega

/-- The stored row `165` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row165 :
    slotLookup (224 * 1401) 0 9 opLamP0 165 = opLamProfileRow 0 165 := by
  cega

/-- The stored row `166` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row166 :
    slotLookup (224 * 1401) 0 9 opLamP0 166 = opLamProfileRow 0 166 := by
  cega

/-- The stored row `167` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row167 :
    slotLookup (224 * 1401) 0 9 opLamP0 167 = opLamProfileRow 0 167 := by
  cega

/-- The stored row `168` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row168 :
    slotLookup (224 * 1401) 0 9 opLamP0 168 = opLamProfileRow 0 168 := by
  cega

/-- The stored row `169` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row169 :
    slotLookup (224 * 1401) 0 9 opLamP0 169 = opLamProfileRow 0 169 := by
  cega

/-- The stored row `170` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row170 :
    slotLookup (224 * 1401) 0 9 opLamP0 170 = opLamProfileRow 0 170 := by
  cega

/-- The stored row `171` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row171 :
    slotLookup (224 * 1401) 0 9 opLamP0 171 = opLamProfileRow 0 171 := by
  cega

/-- The stored row `172` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row172 :
    slotLookup (224 * 1401) 0 9 opLamP0 172 = opLamProfileRow 0 172 := by
  cega

/-- The stored row `173` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row173 :
    slotLookup (224 * 1401) 0 9 opLamP0 173 = opLamProfileRow 0 173 := by
  cega

/-- The stored row `174` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row174 :
    slotLookup (224 * 1401) 0 9 opLamP0 174 = opLamProfileRow 0 174 := by
  cega

/-- The stored row `175` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row175 :
    slotLookup (224 * 1401) 0 9 opLamP0 175 = opLamProfileRow 0 175 := by
  cega

/-- The stored row `176` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row176 :
    slotLookup (224 * 1401) 0 9 opLamP0 176 = opLamProfileRow 0 176 := by
  cega

/-- The stored row `177` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row177 :
    slotLookup (224 * 1401) 0 9 opLamP0 177 = opLamProfileRow 0 177 := by
  cega

/-- The stored row `178` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row178 :
    slotLookup (224 * 1401) 0 9 opLamP0 178 = opLamProfileRow 0 178 := by
  cega

/-- The stored row `179` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row179 :
    slotLookup (224 * 1401) 0 9 opLamP0 179 = opLamProfileRow 0 179 := by
  cega

/-- The stored row `180` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row180 :
    slotLookup (224 * 1401) 0 9 opLamP0 180 = opLamProfileRow 0 180 := by
  cega

/-- The stored row `181` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row181 :
    slotLookup (224 * 1401) 0 9 opLamP0 181 = opLamProfileRow 0 181 := by
  cega

/-- The stored row `182` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row182 :
    slotLookup (224 * 1401) 0 9 opLamP0 182 = opLamProfileRow 0 182 := by
  cega

/-- The stored row `183` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row183 :
    slotLookup (224 * 1401) 0 9 opLamP0 183 = opLamProfileRow 0 183 := by
  cega

/-- The stored row `184` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row184 :
    slotLookup (224 * 1401) 0 9 opLamP0 184 = opLamProfileRow 0 184 := by
  cega

/-- The stored row `185` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row185 :
    slotLookup (224 * 1401) 0 9 opLamP0 185 = opLamProfileRow 0 185 := by
  cega

/-- The stored row `186` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row186 :
    slotLookup (224 * 1401) 0 9 opLamP0 186 = opLamProfileRow 0 186 := by
  cega

/-- The stored row `187` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row187 :
    slotLookup (224 * 1401) 0 9 opLamP0 187 = opLamProfileRow 0 187 := by
  cega

/-- The stored row `188` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row188 :
    slotLookup (224 * 1401) 0 9 opLamP0 188 = opLamProfileRow 0 188 := by
  cega

/-- The stored row `189` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row189 :
    slotLookup (224 * 1401) 0 9 opLamP0 189 = opLamProfileRow 0 189 := by
  cega

/-- The stored row `190` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row190 :
    slotLookup (224 * 1401) 0 9 opLamP0 190 = opLamProfileRow 0 190 := by
  cega

/-- The stored row `191` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row191 :
    slotLookup (224 * 1401) 0 9 opLamP0 191 = opLamProfileRow 0 191 := by
  cega

/-- The stored row `192` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row192 :
    slotLookup (224 * 1401) 0 9 opLamP0 192 = opLamProfileRow 0 192 := by
  cega

/-- The stored row `193` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row193 :
    slotLookup (224 * 1401) 0 9 opLamP0 193 = opLamProfileRow 0 193 := by
  cega

/-- The stored row `194` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row194 :
    slotLookup (224 * 1401) 0 9 opLamP0 194 = opLamProfileRow 0 194 := by
  cega

/-- The stored row `195` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row195 :
    slotLookup (224 * 1401) 0 9 opLamP0 195 = opLamProfileRow 0 195 := by
  cega

/-- The stored row `196` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row196 :
    slotLookup (224 * 1401) 0 9 opLamP0 196 = opLamProfileRow 0 196 := by
  cega

/-- The stored row `197` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row197 :
    slotLookup (224 * 1401) 0 9 opLamP0 197 = opLamProfileRow 0 197 := by
  cega

/-- The stored row `198` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row198 :
    slotLookup (224 * 1401) 0 9 opLamP0 198 = opLamProfileRow 0 198 := by
  cega

/-- The stored row `199` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row199 :
    slotLookup (224 * 1401) 0 9 opLamP0 199 = opLamProfileRow 0 199 := by
  cega

/-- The stored rows `150` to `199` of the family `0` of the profile are the rows of the
program. -/
theorem opLamP0_rows03 {l : ℕ} (h0 : 150 ≤ l) (h1 : l < 200) :
    slotLookup (224 * 1401) 0 9 opLamP0 l = opLamProfileRow 0 l := by
  interval_cases l
  exacts [opLamP0_row150, opLamP0_row151, opLamP0_row152, opLamP0_row153, opLamP0_row154,
    opLamP0_row155, opLamP0_row156, opLamP0_row157, opLamP0_row158, opLamP0_row159,
    opLamP0_row160, opLamP0_row161, opLamP0_row162, opLamP0_row163, opLamP0_row164,
    opLamP0_row165, opLamP0_row166, opLamP0_row167, opLamP0_row168, opLamP0_row169,
    opLamP0_row170, opLamP0_row171, opLamP0_row172, opLamP0_row173, opLamP0_row174,
    opLamP0_row175, opLamP0_row176, opLamP0_row177, opLamP0_row178, opLamP0_row179,
    opLamP0_row180, opLamP0_row181, opLamP0_row182, opLamP0_row183, opLamP0_row184,
    opLamP0_row185, opLamP0_row186, opLamP0_row187, opLamP0_row188, opLamP0_row189,
    opLamP0_row190, opLamP0_row191, opLamP0_row192, opLamP0_row193, opLamP0_row194,
    opLamP0_row195, opLamP0_row196, opLamP0_row197, opLamP0_row198, opLamP0_row199]

end NavierStokes.Nonuniqueness.Exact.November
