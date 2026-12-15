/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import CAS.Numerics.Json

public import Mathlib.Data.Rat.Init

/-!
# The cuts of the column bounds of the windows of `C₄(τ)` for `m ≥ 1.338749`

The closed bounds `shearColumnWindowBound κ m_{j+1}` and `shearColumnTailBound κ` of the costs
`C_{mid,1}` of the windows `[m_j, m_{j+1}]` and `m ≥ m4` of `C₄(τ)` (Part I, Lemma 3.5 for `u_y`)
take a cut `κ_j > 0` with `(m_j² + 3) κ_j ≤ 2 (m_j² - 1)` and `2κ_j³ + κ_j² + 2κ_j ≤ m_j² - 1`:
below `p = 1 + κ_j` the edge of the remainder forces `q² > κ_j (p - 1)`. The cuts are rationals
just below the largest admissible values, chosen in floats.
-/

@[expose] public section

namespace HolderConstants

/-- The cut `κ₁ = 63/200` of the column bound of the window `[m1, m2]` of `C₄(τ)`. -/
def uyFarKappa1 : ℚ :=
  json_data% (include_str "Column.json") "uyFarKappa1"

/-- The cut `κ₂ = 3/4` of the column bound of the window `[m2, m3]` of `C₄(τ)`. -/
def uyFarKappa2 : ℚ :=
  json_data% (include_str "Column.json") "uyFarKappa2"

/-- The cut `κ₃ = 3/2` of the column bound of the window `[m3, m4]` of `C₄(τ)`. -/
def uyFarKappa3 : ℚ :=
  json_data% (include_str "Column.json") "uyFarKappa3"

/-- The cut `κ₄ = 39/20` of the column bound of the last window `m ≥ m4` of `C₄(τ)`. -/
def uyFarKappa4 : ℚ :=
  json_data% (include_str "Column.json") "uyFarKappa4"

end HolderConstants
