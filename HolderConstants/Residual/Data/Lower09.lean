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
# The stored walks of the lower table of `v_x`, entries 58 to 65 of 87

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

/-- The entry 58 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower58 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower09.json") "residualLower58"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 58 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft58 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower09.json") "residualLeft58"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 58 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight58 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower09.json") "residualRight58"

/-- The entry 59 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower59 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower09.json") "residualLower59"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 59 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft59 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower09.json") "residualLeft59"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 59 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight59 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower09.json") "residualRight59"

/-- The entry 60 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower60 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower09.json") "residualLower60"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 60 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft60 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower09.json") "residualLeft60"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 60 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight60 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower09.json") "residualRight60"

/-- The entry 61 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower61 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower09.json") "residualLower61"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 61 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft61 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower09.json") "residualLeft61"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 61 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight61 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower09.json") "residualRight61"

/-- The entry 62 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower62 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower09.json") "residualLower62"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 62 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft62 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower09.json") "residualLeft62"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 62 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight62 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower09.json") "residualRight62"

/-- The entry 63 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower63 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower09.json") "residualLower63"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 63 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft63 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower09.json") "residualLeft63"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 63 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight63 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower09.json") "residualRight63"

/-- The entry 64 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower64 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower09.json") "residualLower64"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 64 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft64 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower09.json") "residualLeft64"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 64 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight64 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower09.json") "residualRight64"

/-- The entry 65 of the lower table of `v_x`: the slab `[ℓ, u]` and `N` of
`shearLowerSlab ℓ u`, in units of `2^-64`. -/
def residualLower65 : ℚ × ℚ × ℤ :=
  json_data% (include_str "Lower09.json") "residualLower65"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 65 of `v_x` to the left of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualLeft65 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower09.json") "residualLeft65"

set_option maxRecDepth 100000 in
/-- The stored walk of the lower cost of the entry 65 of `v_x` to the right of `p = 1`: the rows
`(w, S)` of its nodes and partial sums, in units of `2^-64`. -/
def residualRight65 : List (ℚ × ℤ) :=
  json_data% (include_str "Lower09.json") "residualRight65"

end HolderConstants
