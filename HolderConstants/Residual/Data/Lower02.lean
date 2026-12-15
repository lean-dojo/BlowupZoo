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
# The stored walks of the lower table of `v_x`, entries 8 to 14 of 87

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

/-- The entry 8 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower8 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower02.json") "residualLower8"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 8 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft8 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower02.json") "residualLeft8"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 8 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight8 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower02.json") "residualRight8"

/-- The entry 9 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower9 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower02.json") "residualLower9"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 9 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft9 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower02.json") "residualLeft9"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 9 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight9 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower02.json") "residualRight9"

/-- The entry 10 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower10 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower02.json") "residualLower10"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 10 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft10 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower02.json") "residualLeft10"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 10 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight10 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower02.json") "residualRight10"

/-- The entry 11 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower11 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower02.json") "residualLower11"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 11 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft11 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower02.json") "residualLeft11"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 11 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight11 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower02.json") "residualRight11"

/-- The entry 12 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower12 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower02.json") "residualLower12"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 12 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft12 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower02.json") "residualLeft12"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 12 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight12 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower02.json") "residualRight12"

/-- The entry 13 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower13 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower02.json") "residualLower13"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 13 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft13 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower02.json") "residualLeft13"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 13 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight13 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower02.json") "residualRight13"

/-- The entry 14 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower14 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower02.json") "residualLower14"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 14 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft14 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower02.json") "residualLeft14"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 14 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight14 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower02.json") "residualRight14"

end HolderConstants
