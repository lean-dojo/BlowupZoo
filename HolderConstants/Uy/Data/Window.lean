/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import CAS.Numerics.Json

public import HolderConstants.Vertical.Data.Rule
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The rational bounds of the windows of `C₄(τ)` near `m = 1`

The checks `shearWindowCheck` of the windows `[m_j, m_{j+1}]` of `C₄(τ)` (Part I, Lemma 3.5 for
`u_y`) take the bound `uyOuterBound N_j` of `C_out(m_j)` from the value `N_j` of its outer walk, a
rational bound of `C_in`, rationals around `π` and below `√2`, and for each window rationals
`r_j ≥ √δ_j` and `c_j ≥ √(2 (1 + δ_j))`, `δ_j = m_{j+1} - 1`. The `r_j` and `c_j` are the square
roots rounded up to `10^-7` plus `10^-7`.
-/

@[expose] public section

namespace HolderConstants

/-- The bound `4 (N/2^64 + 232/2^20)` of `C_out(m₀)` from the value `N` of the outer walk from `m₀`
to `R = (2^20)²` (`shearVerticalOuterCost_le_rat_of_walk`). -/
def uyOuterBound (N : ℤ) : ℚ := 4 * ((N : ℚ) / 2 ^ 64 + 232 / verticalHighRoot)

/-- A rational above `C_in`, from the walks of rows and of the remainder of `C₃(τ)`
(`shearVerticalInnerCost_le_of_check`; the bound there is `3.5149998`). -/
def uyInnerBound : ℚ :=
  json_data% (include_str "Window.json") "uyInnerBound"

/-- The six digits `3.141593` of `π`, above `π` (`Real.pi_lt_d6`). -/
def uyPiHigh : ℚ :=
  json_data% (include_str "Window.json") "uyPiHigh"

/-- `π ≤ 3.141593`. -/
theorem pi_le_uyPiHigh : Real.pi ≤ uyPiHigh := by
  have := Real.pi_lt_d6
  norm_num [uyPiHigh] at this ⊢
  linarith

/-- The five digits `1.41421` of `√2`, below `√2`. -/
def uySqrtTwoLow : ℚ :=
  json_data% (include_str "Window.json") "uySqrtTwoLow"

/-- A rational above `√δ₀`, `δ₀ = uyNode1 - 1`, for the window `(1, m₁]`. -/
def uyRoot0 : ℚ :=
  json_data% (include_str "Window.json") "uyRoot0"

/-- A rational above `√(2 (1 + δ₀))`, `δ₀ = uyNode1 - 1`, for the window `(1, m₁]`. -/
def uySide0 : ℚ :=
  json_data% (include_str "Window.json") "uySide0"

/-- A rational above `√δ₁`, `δ₁ = uyNode2 - 1`. -/
def uyRoot1 : ℚ :=
  json_data% (include_str "Window.json") "uyRoot1"

/-- A rational above `√δ₂`, `δ₂ = uyNode3 - 1`. -/
def uyRoot2 : ℚ :=
  json_data% (include_str "Window.json") "uyRoot2"

/-- A rational above `√δ₃`, `δ₃ = uyNode4 - 1`. -/
def uyRoot3 : ℚ :=
  json_data% (include_str "Window.json") "uyRoot3"

/-- A rational above `√δ₄`, `δ₄ = uyNode5 - 1`. -/
def uyRoot4 : ℚ :=
  json_data% (include_str "Window.json") "uyRoot4"

/-- A rational above `√(2 (1 + δ₁))`, `δ₁ = uyNode2 - 1`. -/
def uySide1 : ℚ :=
  json_data% (include_str "Window.json") "uySide1"

/-- A rational above `√(2 (1 + δ₂))`, `δ₂ = uyNode3 - 1`. -/
def uySide2 : ℚ :=
  json_data% (include_str "Window.json") "uySide2"

/-- A rational above `√(2 (1 + δ₃))`, `δ₃ = uyNode4 - 1`. -/
def uySide3 : ℚ :=
  json_data% (include_str "Window.json") "uySide3"

/-- A rational above `√(2 (1 + δ₄))`, `δ₄ = uyNode5 - 1`. -/
def uySide4 : ℚ :=
  json_data% (include_str "Window.json") "uySide4"

end HolderConstants
