/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import CAS.Numerics.Json

public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Rat.Init

/-!
# The stored walks of the lower table of `v_x`, entries 73 to 79 of 87

The entries `(ℓ, u, N)` of the lower table of the constant `C₁(τ)` of the estimate of `v_x`
(Part I, Lemma 3.4) above the height `1/16`, with the stored walks of PDEAtlas's lower cost
`shearLowerSlab ℓ u`: the walk of its columns to the left of `p = 1`, from `0` to `1 - 2^-12`, and
the walk to the right, from `1 + 2^-12` to `9`. The slabs `[ℓ, u]` are groups of slabs of
PDEAtlas's mesh `shearResidualNext (1/128)`; the last entry is the top `[64, ∞)`. The values were
computed by Lean's interpreter; the kernel checks every step of the walks in
`HolderConstants.Residual.LowerSteps`.
-/

@[expose] public section

namespace HolderConstants

/-- The entry 73 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower73 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower11.json") "residualLower73"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 73 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft73 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower11.json") "residualLeft73"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 73 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight73 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower11.json") "residualRight73"

/-- The entry 74 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower74 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower11.json") "residualLower74"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 74 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft74 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower11.json") "residualLeft74"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 74 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight74 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower11.json") "residualRight74"

/-- The entry 75 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower75 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower11.json") "residualLower75"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 75 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft75 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower11.json") "residualLeft75"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 75 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight75 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower11.json") "residualRight75"

/-- The entry 76 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower76 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower11.json") "residualLower76"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 76 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft76 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower11.json") "residualLeft76"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 76 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight76 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower11.json") "residualRight76"

/-- The entry 77 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower77 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower11.json") "residualLower77"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 77 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft77 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower11.json") "residualLeft77"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 77 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight77 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower11.json") "residualRight77"

/-- The entry 78 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower78 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower11.json") "residualLower78"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 78 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft78 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower11.json") "residualLeft78"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 78 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight78 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower11.json") "residualRight78"

/-- The entry 79 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower79 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower11.json") "residualLower79"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 79 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft79 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower11.json") "residualLeft79"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 79 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight79 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower11.json") "residualRight79"

end HolderConstants
