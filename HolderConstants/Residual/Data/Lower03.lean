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
# The stored walks of the lower table of `v_x`, entries 15 to 21 of 87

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

/-- The entry 15 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower15 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower03.json") "residualLower15"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 15 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft15 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower03.json") "residualLeft15"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 15 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight15 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower03.json") "residualRight15"

/-- The entry 16 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower16 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower03.json") "residualLower16"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 16 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft16 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower03.json") "residualLeft16"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 16 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight16 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower03.json") "residualRight16"

/-- The entry 17 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower17 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower03.json") "residualLower17"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 17 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft17 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower03.json") "residualLeft17"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 17 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight17 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower03.json") "residualRight17"

/-- The entry 18 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower18 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower03.json") "residualLower18"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 18 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft18 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower03.json") "residualLeft18"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 18 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight18 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower03.json") "residualRight18"

/-- The entry 19 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower19 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower03.json") "residualLower19"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 19 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft19 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower03.json") "residualLeft19"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 19 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight19 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower03.json") "residualRight19"

/-- The entry 20 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower20 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower03.json") "residualLower20"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 20 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft20 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower03.json") "residualLeft20"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 20 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight20 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower03.json") "residualRight20"

/-- The entry 21 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower21 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower03.json") "residualLower21"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 21 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft21 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower03.json") "residualLeft21"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 21 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight21 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower03.json") "residualRight21"

end HolderConstants
