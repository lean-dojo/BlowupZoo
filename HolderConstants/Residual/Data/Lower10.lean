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
# The stored walks of the lower table of `v_x`, entries 66 to 72 of 87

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

/-- The entry 66 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower66 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower10.json") "residualLower66"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 66 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft66 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower10.json") "residualLeft66"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 66 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight66 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower10.json") "residualRight66"

/-- The entry 67 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower67 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower10.json") "residualLower67"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 67 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft67 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower10.json") "residualLeft67"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 67 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight67 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower10.json") "residualRight67"

/-- The entry 68 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower68 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower10.json") "residualLower68"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 68 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft68 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower10.json") "residualLeft68"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 68 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight68 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower10.json") "residualRight68"

/-- The entry 69 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower69 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower10.json") "residualLower69"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 69 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft69 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower10.json") "residualLeft69"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 69 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight69 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower10.json") "residualRight69"

/-- The entry 70 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower70 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower10.json") "residualLower70"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 70 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft70 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower10.json") "residualLeft70"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 70 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight70 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower10.json") "residualRight70"

/-- The entry 71 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower71 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower10.json") "residualLower71"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 71 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft71 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower10.json") "residualLeft71"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 71 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight71 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower10.json") "residualRight71"

/-- The entry 72 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower72 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower10.json") "residualLower72"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 72 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft72 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower10.json") "residualLeft72"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 72 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight72 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower10.json") "residualRight72"

end HolderConstants
