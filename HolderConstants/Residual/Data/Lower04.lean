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
# The stored walks of the lower table of `v_x`, entries 22 to 28 of 87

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

/-- The entry 22 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower22 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower04.json") "residualLower22"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 22 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft22 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower04.json") "residualLeft22"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 22 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight22 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower04.json") "residualRight22"

/-- The entry 23 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower23 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower04.json") "residualLower23"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 23 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft23 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower04.json") "residualLeft23"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 23 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight23 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower04.json") "residualRight23"

/-- The entry 24 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower24 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower04.json") "residualLower24"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 24 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft24 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower04.json") "residualLeft24"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 24 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight24 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower04.json") "residualRight24"

/-- The entry 25 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower25 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower04.json") "residualLower25"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 25 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft25 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower04.json") "residualLeft25"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 25 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight25 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower04.json") "residualRight25"

/-- The entry 26 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower26 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower04.json") "residualLower26"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 26 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft26 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower04.json") "residualLeft26"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 26 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight26 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower04.json") "residualRight26"

/-- The entry 27 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower27 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower04.json") "residualLower27"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 27 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft27 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower04.json") "residualLeft27"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 27 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight27 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower04.json") "residualRight27"

/-- The entry 28 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower28 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower04.json") "residualLower28"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 28 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft28 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower04.json") "residualLeft28"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 28 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight28 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower04.json") "residualRight28"

end HolderConstants
