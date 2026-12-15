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
# The stored walks of the lower table of `v_x`, entries 29 to 36 of 87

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

/-- The entry 29 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower29 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower05.json") "residualLower29"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 29 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft29 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower05.json") "residualLeft29"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 29 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight29 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower05.json") "residualRight29"

/-- The entry 30 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower30 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower05.json") "residualLower30"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 30 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft30 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower05.json") "residualLeft30"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 30 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight30 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower05.json") "residualRight30"

/-- The entry 31 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower31 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower05.json") "residualLower31"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 31 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft31 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower05.json") "residualLeft31"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 31 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight31 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower05.json") "residualRight31"

/-- The entry 32 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower32 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower05.json") "residualLower32"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 32 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft32 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower05.json") "residualLeft32"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 32 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight32 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower05.json") "residualRight32"

/-- The entry 33 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower33 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower05.json") "residualLower33"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 33 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft33 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower05.json") "residualLeft33"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 33 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight33 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower05.json") "residualRight33"

/-- The entry 34 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower34 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower05.json") "residualLower34"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 34 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft34 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower05.json") "residualLeft34"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 34 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight34 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower05.json") "residualRight34"

/-- The entry 35 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower35 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower05.json") "residualLower35"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 35 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft35 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower05.json") "residualLeft35"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 35 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight35 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower05.json") "residualRight35"

/-- The entry 36 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower36 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower05.json") "residualLower36"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 36 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft36 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower05.json") "residualLeft36"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 36 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight36 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower05.json") "residualRight36"

end HolderConstants
