/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import CAS.Numerics.Json

public import Mathlib.Data.Rat.Init

/-!
# The rule of the three walks of `C₃(τ)`

The constant `C₃(τ)` of the estimate of `v_x` in `y` (Part I, Lemma 3.5) is bounded by three walks
of PDEAtlas: the outer walk of the slabs `shearSlabRight` on the mesh `shearNextHeight` from
`a = (2^-15)²` to `R = (2^20)²`, the walk of the rows `shearRowSlab` on the mesh `shearNextHeight`
from `b = (2^-15)²` to `0.5774`, and the walk of the remainder on the mesh `shearNextRow` from `0`
to `1 - δ`, `δ = (2^-15)²`. The ratios of the cells in `p` of the outer slabs and of the meshes in
`t` and `q` are `shearCellRatio = 1/16`; the ratios below and the roots of the ends are the data of
the walks, whose steps the kernel checks in `HolderConstants.Vertical.Steps`.
-/

@[expose] public section

namespace HolderConstants

/-- The ratio `1/8` of the cells in `p` of the row slabs `shearRowSlab` of `C₃(τ)`. -/
def verticalRowRatio : ℚ :=
  json_data% (include_str "Rule.json") "verticalRowRatio"

/-- The ratio `1/64` of the mesh `shearNextRow` of the walk of the remainder of `C₃(τ)`. -/
def verticalRemainderRatio : ℚ :=
  json_data% (include_str "Rule.json") "verticalRemainderRatio"

/-- The root `2^-15` of the first height `a = (2^-15)²` of the outer walk of `C₃(τ)`, of the first
height `b = (2^-15)²` of its walk of rows and of the gap `δ = (2^-15)²` of the end `1 - δ` of its
walk of the remainder. -/
def verticalLowRoot : ℚ :=
  json_data% (include_str "Rule.json") "verticalLowRoot"

/-- The root `2^20` of the last height `R = (2^20)²` of the outer walk of `C₃(τ)`. -/
def verticalHighRoot : ℚ :=
  json_data% (include_str "Rule.json") "verticalHighRoot"

/-- The last height `0.5774` of the walk of rows of `C₃(τ)`, above which PDEAtlas's row density
vanishes (`lintegral_shearRowDensity_top`). -/
def verticalRowEnd : ℚ :=
  json_data% (include_str "Rule.json") "verticalRowEnd"

end HolderConstants
