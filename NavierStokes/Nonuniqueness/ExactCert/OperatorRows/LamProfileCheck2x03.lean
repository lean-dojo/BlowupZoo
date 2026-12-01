/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamProfile2

/-!
# The stored angular rows `150` to `199` of the family `2` of the profile

## Motivation

The literal `opLamP2` of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
was computed by compiled code. Are its rows `150` to `199` the rows of the program?

## The idea

The kernel computes each row `opLamProfileRow 2 l` from the table of central binomial
coefficients and compares it with the stored row, read by `slotLookup`. Each row is one
declaration, because the kernel keeps every value that it computes until the end of a
declaration.

## Main results

One example (the November data).

* `opLamP2_row150` to `opLamP2_row199`: one stored row each is the
  row of the program.
* `opLamP2_rows03`: the same for every row from `150` to `199`.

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

/-- The stored row `150` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row150 :
    slotLookup (224 * 1401) 0 9 opLamP2 150 = opLamProfileRow 2 150 := by
  cega

/-- The stored row `151` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row151 :
    slotLookup (224 * 1401) 0 9 opLamP2 151 = opLamProfileRow 2 151 := by
  cega

/-- The stored row `152` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row152 :
    slotLookup (224 * 1401) 0 9 opLamP2 152 = opLamProfileRow 2 152 := by
  cega

/-- The stored row `153` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row153 :
    slotLookup (224 * 1401) 0 9 opLamP2 153 = opLamProfileRow 2 153 := by
  cega

/-- The stored row `154` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row154 :
    slotLookup (224 * 1401) 0 9 opLamP2 154 = opLamProfileRow 2 154 := by
  cega

/-- The stored row `155` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row155 :
    slotLookup (224 * 1401) 0 9 opLamP2 155 = opLamProfileRow 2 155 := by
  cega

/-- The stored row `156` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row156 :
    slotLookup (224 * 1401) 0 9 opLamP2 156 = opLamProfileRow 2 156 := by
  cega

/-- The stored row `157` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row157 :
    slotLookup (224 * 1401) 0 9 opLamP2 157 = opLamProfileRow 2 157 := by
  cega

/-- The stored row `158` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row158 :
    slotLookup (224 * 1401) 0 9 opLamP2 158 = opLamProfileRow 2 158 := by
  cega

/-- The stored row `159` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row159 :
    slotLookup (224 * 1401) 0 9 opLamP2 159 = opLamProfileRow 2 159 := by
  cega

/-- The stored row `160` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row160 :
    slotLookup (224 * 1401) 0 9 opLamP2 160 = opLamProfileRow 2 160 := by
  cega

/-- The stored row `161` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row161 :
    slotLookup (224 * 1401) 0 9 opLamP2 161 = opLamProfileRow 2 161 := by
  cega

/-- The stored row `162` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row162 :
    slotLookup (224 * 1401) 0 9 opLamP2 162 = opLamProfileRow 2 162 := by
  cega

/-- The stored row `163` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row163 :
    slotLookup (224 * 1401) 0 9 opLamP2 163 = opLamProfileRow 2 163 := by
  cega

/-- The stored row `164` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row164 :
    slotLookup (224 * 1401) 0 9 opLamP2 164 = opLamProfileRow 2 164 := by
  cega

/-- The stored row `165` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row165 :
    slotLookup (224 * 1401) 0 9 opLamP2 165 = opLamProfileRow 2 165 := by
  cega

/-- The stored row `166` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row166 :
    slotLookup (224 * 1401) 0 9 opLamP2 166 = opLamProfileRow 2 166 := by
  cega

/-- The stored row `167` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row167 :
    slotLookup (224 * 1401) 0 9 opLamP2 167 = opLamProfileRow 2 167 := by
  cega

/-- The stored row `168` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row168 :
    slotLookup (224 * 1401) 0 9 opLamP2 168 = opLamProfileRow 2 168 := by
  cega

/-- The stored row `169` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row169 :
    slotLookup (224 * 1401) 0 9 opLamP2 169 = opLamProfileRow 2 169 := by
  cega

/-- The stored row `170` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row170 :
    slotLookup (224 * 1401) 0 9 opLamP2 170 = opLamProfileRow 2 170 := by
  cega

/-- The stored row `171` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row171 :
    slotLookup (224 * 1401) 0 9 opLamP2 171 = opLamProfileRow 2 171 := by
  cega

/-- The stored row `172` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row172 :
    slotLookup (224 * 1401) 0 9 opLamP2 172 = opLamProfileRow 2 172 := by
  cega

/-- The stored row `173` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row173 :
    slotLookup (224 * 1401) 0 9 opLamP2 173 = opLamProfileRow 2 173 := by
  cega

/-- The stored row `174` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row174 :
    slotLookup (224 * 1401) 0 9 opLamP2 174 = opLamProfileRow 2 174 := by
  cega

/-- The stored row `175` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row175 :
    slotLookup (224 * 1401) 0 9 opLamP2 175 = opLamProfileRow 2 175 := by
  cega

/-- The stored row `176` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row176 :
    slotLookup (224 * 1401) 0 9 opLamP2 176 = opLamProfileRow 2 176 := by
  cega

/-- The stored row `177` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row177 :
    slotLookup (224 * 1401) 0 9 opLamP2 177 = opLamProfileRow 2 177 := by
  cega

/-- The stored row `178` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row178 :
    slotLookup (224 * 1401) 0 9 opLamP2 178 = opLamProfileRow 2 178 := by
  cega

/-- The stored row `179` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row179 :
    slotLookup (224 * 1401) 0 9 opLamP2 179 = opLamProfileRow 2 179 := by
  cega

/-- The stored row `180` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row180 :
    slotLookup (224 * 1401) 0 9 opLamP2 180 = opLamProfileRow 2 180 := by
  cega

/-- The stored row `181` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row181 :
    slotLookup (224 * 1401) 0 9 opLamP2 181 = opLamProfileRow 2 181 := by
  cega

/-- The stored row `182` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row182 :
    slotLookup (224 * 1401) 0 9 opLamP2 182 = opLamProfileRow 2 182 := by
  cega

/-- The stored row `183` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row183 :
    slotLookup (224 * 1401) 0 9 opLamP2 183 = opLamProfileRow 2 183 := by
  cega

/-- The stored row `184` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row184 :
    slotLookup (224 * 1401) 0 9 opLamP2 184 = opLamProfileRow 2 184 := by
  cega

/-- The stored row `185` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row185 :
    slotLookup (224 * 1401) 0 9 opLamP2 185 = opLamProfileRow 2 185 := by
  cega

/-- The stored row `186` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row186 :
    slotLookup (224 * 1401) 0 9 opLamP2 186 = opLamProfileRow 2 186 := by
  cega

/-- The stored row `187` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row187 :
    slotLookup (224 * 1401) 0 9 opLamP2 187 = opLamProfileRow 2 187 := by
  cega

/-- The stored row `188` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row188 :
    slotLookup (224 * 1401) 0 9 opLamP2 188 = opLamProfileRow 2 188 := by
  cega

/-- The stored row `189` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row189 :
    slotLookup (224 * 1401) 0 9 opLamP2 189 = opLamProfileRow 2 189 := by
  cega

/-- The stored row `190` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row190 :
    slotLookup (224 * 1401) 0 9 opLamP2 190 = opLamProfileRow 2 190 := by
  cega

/-- The stored row `191` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row191 :
    slotLookup (224 * 1401) 0 9 opLamP2 191 = opLamProfileRow 2 191 := by
  cega

/-- The stored row `192` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row192 :
    slotLookup (224 * 1401) 0 9 opLamP2 192 = opLamProfileRow 2 192 := by
  cega

/-- The stored row `193` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row193 :
    slotLookup (224 * 1401) 0 9 opLamP2 193 = opLamProfileRow 2 193 := by
  cega

/-- The stored row `194` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row194 :
    slotLookup (224 * 1401) 0 9 opLamP2 194 = opLamProfileRow 2 194 := by
  cega

/-- The stored row `195` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row195 :
    slotLookup (224 * 1401) 0 9 opLamP2 195 = opLamProfileRow 2 195 := by
  cega

/-- The stored row `196` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row196 :
    slotLookup (224 * 1401) 0 9 opLamP2 196 = opLamProfileRow 2 196 := by
  cega

/-- The stored row `197` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row197 :
    slotLookup (224 * 1401) 0 9 opLamP2 197 = opLamProfileRow 2 197 := by
  cega

/-- The stored row `198` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row198 :
    slotLookup (224 * 1401) 0 9 opLamP2 198 = opLamProfileRow 2 198 := by
  cega

/-- The stored row `199` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row199 :
    slotLookup (224 * 1401) 0 9 opLamP2 199 = opLamProfileRow 2 199 := by
  cega

/-- The stored rows `150` to `199` of the family `2` of the profile are the rows of the
program. -/
theorem opLamP2_rows03 {l : ℕ} (h0 : 150 ≤ l) (h1 : l < 200) :
    slotLookup (224 * 1401) 0 9 opLamP2 l = opLamProfileRow 2 l := by
  interval_cases l
  exacts [opLamP2_row150, opLamP2_row151, opLamP2_row152, opLamP2_row153, opLamP2_row154,
    opLamP2_row155, opLamP2_row156, opLamP2_row157, opLamP2_row158, opLamP2_row159,
    opLamP2_row160, opLamP2_row161, opLamP2_row162, opLamP2_row163, opLamP2_row164,
    opLamP2_row165, opLamP2_row166, opLamP2_row167, opLamP2_row168, opLamP2_row169,
    opLamP2_row170, opLamP2_row171, opLamP2_row172, opLamP2_row173, opLamP2_row174,
    opLamP2_row175, opLamP2_row176, opLamP2_row177, opLamP2_row178, opLamP2_row179,
    opLamP2_row180, opLamP2_row181, opLamP2_row182, opLamP2_row183, opLamP2_row184,
    opLamP2_row185, opLamP2_row186, opLamP2_row187, opLamP2_row188, opLamP2_row189,
    opLamP2_row190, opLamP2_row191, opLamP2_row192, opLamP2_row193, opLamP2_row194,
    opLamP2_row195, opLamP2_row196, opLamP2_row197, opLamP2_row198, opLamP2_row199]

end NavierStokes.Nonuniqueness.Exact.November
