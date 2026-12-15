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
# The stored walks of the lower table of `v_x`, entries 51 to 57 of 87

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

/-- The entry 51 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower51 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower08.json") "residualLower51"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 51 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft51 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower08.json") "residualLeft51"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 51 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight51 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower08.json") "residualRight51"

/-- The entry 52 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower52 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower08.json") "residualLower52"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 52 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft52 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower08.json") "residualLeft52"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 52 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight52 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower08.json") "residualRight52"

/-- The entry 53 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower53 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower08.json") "residualLower53"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 53 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft53 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower08.json") "residualLeft53"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 53 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight53 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower08.json") "residualRight53"

/-- The entry 54 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower54 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower08.json") "residualLower54"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 54 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft54 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower08.json") "residualLeft54"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 54 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight54 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower08.json") "residualRight54"

/-- The entry 55 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower55 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower08.json") "residualLower55"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 55 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft55 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower08.json") "residualLeft55"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 55 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight55 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower08.json") "residualRight55"

/-- The entry 56 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower56 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower08.json") "residualLower56"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 56 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft56 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower08.json") "residualLeft56"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 56 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight56 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower08.json") "residualRight56"

/-- The entry 57 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower57 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower08.json") "residualLower57"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 57 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft57 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower08.json") "residualLeft57"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 57 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight57 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower08.json") "residualRight57"

end HolderConstants
