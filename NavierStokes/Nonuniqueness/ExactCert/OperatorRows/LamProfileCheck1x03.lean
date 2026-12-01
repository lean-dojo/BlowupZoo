/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamProfile1

/-!
# The stored angular rows `150` to `199` of the family `1` of the profile

## Motivation

The literal `opLamP1` of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
was computed by compiled code. Are its rows `150` to `199` the rows of the program?

## The idea

The kernel computes each row `opLamProfileRow 1 l` from the table of central binomial
coefficients and compares it with the stored row, read by `slotLookup`. Each row is one
declaration, because the kernel keeps every value that it computes until the end of a
declaration.

## Main results

One example (the November data).

* `opLamP1_row150` to `opLamP1_row199`: one stored row each is the
  row of the program.
* `opLamP1_rows03`: the same for every row from `150` to `199`.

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

/-- The stored row `150` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row150 :
    slotLookup (224 * 1401) 0 9 opLamP1 150 = opLamProfileRow 1 150 := by
  cega

/-- The stored row `151` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row151 :
    slotLookup (224 * 1401) 0 9 opLamP1 151 = opLamProfileRow 1 151 := by
  cega

/-- The stored row `152` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row152 :
    slotLookup (224 * 1401) 0 9 opLamP1 152 = opLamProfileRow 1 152 := by
  cega

/-- The stored row `153` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row153 :
    slotLookup (224 * 1401) 0 9 opLamP1 153 = opLamProfileRow 1 153 := by
  cega

/-- The stored row `154` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row154 :
    slotLookup (224 * 1401) 0 9 opLamP1 154 = opLamProfileRow 1 154 := by
  cega

/-- The stored row `155` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row155 :
    slotLookup (224 * 1401) 0 9 opLamP1 155 = opLamProfileRow 1 155 := by
  cega

/-- The stored row `156` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row156 :
    slotLookup (224 * 1401) 0 9 opLamP1 156 = opLamProfileRow 1 156 := by
  cega

/-- The stored row `157` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row157 :
    slotLookup (224 * 1401) 0 9 opLamP1 157 = opLamProfileRow 1 157 := by
  cega

/-- The stored row `158` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row158 :
    slotLookup (224 * 1401) 0 9 opLamP1 158 = opLamProfileRow 1 158 := by
  cega

/-- The stored row `159` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row159 :
    slotLookup (224 * 1401) 0 9 opLamP1 159 = opLamProfileRow 1 159 := by
  cega

/-- The stored row `160` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row160 :
    slotLookup (224 * 1401) 0 9 opLamP1 160 = opLamProfileRow 1 160 := by
  cega

/-- The stored row `161` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row161 :
    slotLookup (224 * 1401) 0 9 opLamP1 161 = opLamProfileRow 1 161 := by
  cega

/-- The stored row `162` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row162 :
    slotLookup (224 * 1401) 0 9 opLamP1 162 = opLamProfileRow 1 162 := by
  cega

/-- The stored row `163` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row163 :
    slotLookup (224 * 1401) 0 9 opLamP1 163 = opLamProfileRow 1 163 := by
  cega

/-- The stored row `164` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row164 :
    slotLookup (224 * 1401) 0 9 opLamP1 164 = opLamProfileRow 1 164 := by
  cega

/-- The stored row `165` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row165 :
    slotLookup (224 * 1401) 0 9 opLamP1 165 = opLamProfileRow 1 165 := by
  cega

/-- The stored row `166` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row166 :
    slotLookup (224 * 1401) 0 9 opLamP1 166 = opLamProfileRow 1 166 := by
  cega

/-- The stored row `167` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row167 :
    slotLookup (224 * 1401) 0 9 opLamP1 167 = opLamProfileRow 1 167 := by
  cega

/-- The stored row `168` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row168 :
    slotLookup (224 * 1401) 0 9 opLamP1 168 = opLamProfileRow 1 168 := by
  cega

/-- The stored row `169` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row169 :
    slotLookup (224 * 1401) 0 9 opLamP1 169 = opLamProfileRow 1 169 := by
  cega

/-- The stored row `170` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row170 :
    slotLookup (224 * 1401) 0 9 opLamP1 170 = opLamProfileRow 1 170 := by
  cega

/-- The stored row `171` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row171 :
    slotLookup (224 * 1401) 0 9 opLamP1 171 = opLamProfileRow 1 171 := by
  cega

/-- The stored row `172` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row172 :
    slotLookup (224 * 1401) 0 9 opLamP1 172 = opLamProfileRow 1 172 := by
  cega

/-- The stored row `173` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row173 :
    slotLookup (224 * 1401) 0 9 opLamP1 173 = opLamProfileRow 1 173 := by
  cega

/-- The stored row `174` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row174 :
    slotLookup (224 * 1401) 0 9 opLamP1 174 = opLamProfileRow 1 174 := by
  cega

/-- The stored row `175` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row175 :
    slotLookup (224 * 1401) 0 9 opLamP1 175 = opLamProfileRow 1 175 := by
  cega

/-- The stored row `176` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row176 :
    slotLookup (224 * 1401) 0 9 opLamP1 176 = opLamProfileRow 1 176 := by
  cega

/-- The stored row `177` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row177 :
    slotLookup (224 * 1401) 0 9 opLamP1 177 = opLamProfileRow 1 177 := by
  cega

/-- The stored row `178` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row178 :
    slotLookup (224 * 1401) 0 9 opLamP1 178 = opLamProfileRow 1 178 := by
  cega

/-- The stored row `179` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row179 :
    slotLookup (224 * 1401) 0 9 opLamP1 179 = opLamProfileRow 1 179 := by
  cega

/-- The stored row `180` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row180 :
    slotLookup (224 * 1401) 0 9 opLamP1 180 = opLamProfileRow 1 180 := by
  cega

/-- The stored row `181` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row181 :
    slotLookup (224 * 1401) 0 9 opLamP1 181 = opLamProfileRow 1 181 := by
  cega

/-- The stored row `182` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row182 :
    slotLookup (224 * 1401) 0 9 opLamP1 182 = opLamProfileRow 1 182 := by
  cega

/-- The stored row `183` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row183 :
    slotLookup (224 * 1401) 0 9 opLamP1 183 = opLamProfileRow 1 183 := by
  cega

/-- The stored row `184` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row184 :
    slotLookup (224 * 1401) 0 9 opLamP1 184 = opLamProfileRow 1 184 := by
  cega

/-- The stored row `185` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row185 :
    slotLookup (224 * 1401) 0 9 opLamP1 185 = opLamProfileRow 1 185 := by
  cega

/-- The stored row `186` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row186 :
    slotLookup (224 * 1401) 0 9 opLamP1 186 = opLamProfileRow 1 186 := by
  cega

/-- The stored row `187` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row187 :
    slotLookup (224 * 1401) 0 9 opLamP1 187 = opLamProfileRow 1 187 := by
  cega

/-- The stored row `188` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row188 :
    slotLookup (224 * 1401) 0 9 opLamP1 188 = opLamProfileRow 1 188 := by
  cega

/-- The stored row `189` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row189 :
    slotLookup (224 * 1401) 0 9 opLamP1 189 = opLamProfileRow 1 189 := by
  cega

/-- The stored row `190` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row190 :
    slotLookup (224 * 1401) 0 9 opLamP1 190 = opLamProfileRow 1 190 := by
  cega

/-- The stored row `191` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row191 :
    slotLookup (224 * 1401) 0 9 opLamP1 191 = opLamProfileRow 1 191 := by
  cega

/-- The stored row `192` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row192 :
    slotLookup (224 * 1401) 0 9 opLamP1 192 = opLamProfileRow 1 192 := by
  cega

/-- The stored row `193` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row193 :
    slotLookup (224 * 1401) 0 9 opLamP1 193 = opLamProfileRow 1 193 := by
  cega

/-- The stored row `194` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row194 :
    slotLookup (224 * 1401) 0 9 opLamP1 194 = opLamProfileRow 1 194 := by
  cega

/-- The stored row `195` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row195 :
    slotLookup (224 * 1401) 0 9 opLamP1 195 = opLamProfileRow 1 195 := by
  cega

/-- The stored row `196` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row196 :
    slotLookup (224 * 1401) 0 9 opLamP1 196 = opLamProfileRow 1 196 := by
  cega

/-- The stored row `197` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row197 :
    slotLookup (224 * 1401) 0 9 opLamP1 197 = opLamProfileRow 1 197 := by
  cega

/-- The stored row `198` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row198 :
    slotLookup (224 * 1401) 0 9 opLamP1 198 = opLamProfileRow 1 198 := by
  cega

/-- The stored row `199` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row199 :
    slotLookup (224 * 1401) 0 9 opLamP1 199 = opLamProfileRow 1 199 := by
  cega

/-- The stored rows `150` to `199` of the family `1` of the profile are the rows of the
program. -/
theorem opLamP1_rows03 {l : ℕ} (h0 : 150 ≤ l) (h1 : l < 200) :
    slotLookup (224 * 1401) 0 9 opLamP1 l = opLamProfileRow 1 l := by
  interval_cases l
  exacts [opLamP1_row150, opLamP1_row151, opLamP1_row152, opLamP1_row153, opLamP1_row154,
    opLamP1_row155, opLamP1_row156, opLamP1_row157, opLamP1_row158, opLamP1_row159,
    opLamP1_row160, opLamP1_row161, opLamP1_row162, opLamP1_row163, opLamP1_row164,
    opLamP1_row165, opLamP1_row166, opLamP1_row167, opLamP1_row168, opLamP1_row169,
    opLamP1_row170, opLamP1_row171, opLamP1_row172, opLamP1_row173, opLamP1_row174,
    opLamP1_row175, opLamP1_row176, opLamP1_row177, opLamP1_row178, opLamP1_row179,
    opLamP1_row180, opLamP1_row181, opLamP1_row182, opLamP1_row183, opLamP1_row184,
    opLamP1_row185, opLamP1_row186, opLamP1_row187, opLamP1_row188, opLamP1_row189,
    opLamP1_row190, opLamP1_row191, opLamP1_row192, opLamP1_row193, opLamP1_row194,
    opLamP1_row195, opLamP1_row196, opLamP1_row197, opLamP1_row198, opLamP1_row199]

end NavierStokes.Nonuniqueness.Exact.November
