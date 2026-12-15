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
# The stored walks of the lower table of `v_x`, entries 80 to 86 of 87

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

/-- The entry 80 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower80 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower12.json") "residualLower80"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 80 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft80 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower12.json") "residualLeft80"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 80 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight80 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower12.json") "residualRight80"

/-- The entry 81 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower81 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower12.json") "residualLower81"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 81 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft81 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower12.json") "residualLeft81"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 81 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight81 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower12.json") "residualRight81"

/-- The entry 82 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower82 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower12.json") "residualLower82"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 82 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft82 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower12.json") "residualLeft82"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 82 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight82 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower12.json") "residualRight82"

/-- The entry 83 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower83 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower12.json") "residualLower83"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 83 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft83 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower12.json") "residualLeft83"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 83 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight83 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower12.json") "residualRight83"

/-- The entry 84 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower84 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower12.json") "residualLower84"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 84 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft84 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower12.json") "residualLeft84"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 84 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight84 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower12.json") "residualRight84"

/-- The entry 85 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower85 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower12.json") "residualLower85"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 85 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft85 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower12.json") "residualLeft85"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 85 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight85 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower12.json") "residualRight85"

/-- The entry 86 of the lower table of `v_x`: the top slab `[ℓ, ∞)`, with `2^64` for
`∞`, and `N` of `shearLowerSlab ℓ 8`, in units of `2^-64`. -/
def residualLower86 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower12.json") "residualLower86"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 86 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft86 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower12.json") "residualLeft86"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 86 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight86 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower12.json") "residualRight86"

end HolderConstants
