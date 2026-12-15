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
# The stored walks of the lower table of `v_x`, entries 0 to 7 of 87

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

/-- The entry 0 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower0 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower01.json") "residualLower0"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 0 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft0 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower01.json") "residualLeft0"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 0 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight0 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower01.json") "residualRight0"

/-- The entry 1 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower1 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower01.json") "residualLower1"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 1 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft1 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower01.json") "residualLeft1"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 1 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight1 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower01.json") "residualRight1"

/-- The entry 2 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower2 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower01.json") "residualLower2"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 2 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft2 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower01.json") "residualLeft2"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 2 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight2 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower01.json") "residualRight2"

/-- The entry 3 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower3 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower01.json") "residualLower3"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 3 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft3 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower01.json") "residualLeft3"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 3 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight3 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower01.json") "residualRight3"

/-- The entry 4 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower4 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower01.json") "residualLower4"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 4 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft4 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower01.json") "residualLeft4"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 4 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight4 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower01.json") "residualRight4"

/-- The entry 5 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower5 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower01.json") "residualLower5"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 5 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft5 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower01.json") "residualLeft5"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 5 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight5 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower01.json") "residualRight5"

/-- The entry 6 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower6 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower01.json") "residualLower6"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 6 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft6 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower01.json") "residualLeft6"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 6 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight6 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower01.json") "residualRight6"

/-- The entry 7 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower7 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower01.json") "residualLower7"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 7 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft7 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower01.json") "residualLeft7"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 7 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight7 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower01.json") "residualRight7"

end HolderConstants
