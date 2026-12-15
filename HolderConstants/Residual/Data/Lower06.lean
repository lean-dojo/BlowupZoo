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
# The stored walks of the lower table of `v_x`, entries 37 to 43 of 87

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

/-- The entry 37 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower37 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower06.json") "residualLower37"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 37 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft37 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower06.json") "residualLeft37"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 37 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight37 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower06.json") "residualRight37"

/-- The entry 38 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower38 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower06.json") "residualLower38"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 38 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft38 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower06.json") "residualLeft38"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 38 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight38 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower06.json") "residualRight38"

/-- The entry 39 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower39 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower06.json") "residualLower39"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 39 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft39 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower06.json") "residualLeft39"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 39 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight39 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower06.json") "residualRight39"

/-- The entry 40 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower40 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower06.json") "residualLower40"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 40 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft40 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower06.json") "residualLeft40"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 40 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight40 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower06.json") "residualRight40"

/-- The entry 41 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower41 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower06.json") "residualLower41"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 41 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft41 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower06.json") "residualLeft41"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 41 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight41 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower06.json") "residualRight41"

/-- The entry 42 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower42 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower06.json") "residualLower42"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 42 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft42 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower06.json") "residualLeft42"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 42 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight42 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower06.json") "residualRight42"

/-- The entry 43 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower43 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower06.json") "residualLower43"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 43 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft43 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower06.json") "residualLeft43"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 43 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight43 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower06.json") "residualRight43"

end HolderConstants
