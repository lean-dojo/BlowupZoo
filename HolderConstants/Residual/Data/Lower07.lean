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
# The stored walks of the lower table of `v_x`, entries 44 to 50 of 87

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

/-- The entry 44 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower44 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower07.json") "residualLower44"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 44 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft44 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower07.json") "residualLeft44"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 44 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight44 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower07.json") "residualRight44"

/-- The entry 45 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower45 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower07.json") "residualLower45"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 45 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft45 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower07.json") "residualLeft45"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 45 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight45 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower07.json") "residualRight45"

/-- The entry 46 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower46 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower07.json") "residualLower46"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 46 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft46 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower07.json") "residualLeft46"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 46 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight46 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower07.json") "residualRight46"

/-- The entry 47 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower47 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower07.json") "residualLower47"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 47 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft47 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower07.json") "residualLeft47"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 47 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight47 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower07.json") "residualRight47"

/-- The entry 48 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower48 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower07.json") "residualLower48"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 48 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft48 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower07.json") "residualLeft48"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 48 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight48 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower07.json") "residualRight48"

/-- The entry 49 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower49 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower07.json") "residualLower49"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 49 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft49 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower07.json") "residualLeft49"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 49 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight49 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower07.json") "residualRight49"

/-- The entry 50 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower50 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower07.json") "residualLower50"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 50 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft50 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower07.json") "residualLeft50"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 50 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight50 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower07.json") "residualRight50"

end HolderConstants
