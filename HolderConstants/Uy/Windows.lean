/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import HolderConstants.Uy.Outer
import HolderConstants.Uy.Data.Window
import HolderConstants.Vertical.Bound
import Upstream.PDEAtlas.Fluid.Incompressible.HalfPlane.SharpHolder.ShearVerticalInnerCheck
import Upstream.PDEAtlas.Fluid.Incompressible.HalfPlane.SharpHolder.ShearVerticalWindows

/-!
# The windows of `C₄(τ)` near `m = 1`

The term `(C_out(m) + τ (C_in + C_{mid,1}(m)))/√2` of `C₄(τ)` (Part I, Lemma 3.5 for `u_y`,
`shearVerticalConstant`) over `π` is at most `2.61` for `1.001 ≤ m ≤ 1.338749`: on each of the
four windows `[m_j, m_{j+1}]` of `HolderConstants.Uy.Data.Rule` by
`shearVerticalTerm_le_of_window_near_one`, with `C_out(m_j)` from the outer walk from `m_j`
(`uyOuter1_walk`, ..., `uyOuter4_walk`) and `C_in` from the walks of `C₃(τ)`.

## Main results

* `uyInnerCost_le`: `C_in ≤ uyInnerBound`.
* `uyNearOne_le`: the bound `2.61` on `(1, m₁]`, by `shearVerticalTerm_le_of_near_one`.
* `uyWindow1_le`, ..., `uyWindow4_le`: the bound `2.61` on the windows.
* `uyWindows_le`: the bound `2.61` for `uyNode1 ≤ m ≤ uyNode5`.
* `uyTerm_le_of_le_node5`: the bound `2.61` for `1 < m ≤ uyNode5`.
-/

open IncompressibleFlow.SharpHolder PDE.Analysis

namespace HolderConstants

/-- `C_in ≤ 3.515001`, from the walks of rows and of the remainder of `C₃(τ)`. -/
theorem uyInnerCost_le : shearVerticalInnerCost ≤ ENNReal.ofReal uyInnerBound :=
  shearVerticalInnerCost_le_of_check verticalRows_walk verticalRemainder_walk (by decide +kernel)

/-- `C_out(m₁)` from the outer walk from `m₁`. -/
theorem uyOuterCost1_le : shearVerticalOuterCost uyNode1 ≤
    ENNReal.ofReal (uyOuterBound uyOuter1Sum) :=
  shearVerticalOuterCost_le_rat_of_walk (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) uyOuter1_walk

/-- `C_out(m₂)` from the outer walk from `m₂`. -/
theorem uyOuterCost2_le : shearVerticalOuterCost uyNode2 ≤
    ENNReal.ofReal (uyOuterBound uyOuter2Sum) :=
  shearVerticalOuterCost_le_rat_of_walk (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) uyOuter2_walk

/-- `C_out(m₃)` from the outer walk from `m₃`. -/
theorem uyOuterCost3_le : shearVerticalOuterCost uyNode3 ≤
    ENNReal.ofReal (uyOuterBound uyOuter3Sum) :=
  shearVerticalOuterCost_le_rat_of_walk (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) uyOuter3_walk

/-- `C_out(m₄)` from the outer walk from `m₄`. -/
theorem uyOuterCost4_le : shearVerticalOuterCost uyNode4 ≤
    ENNReal.ofReal (uyOuterBound uyOuter4Sum) :=
  shearVerticalOuterCost_le_rat_of_walk (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) uyOuter4_walk

/-- The term of `C₄(τ)` over `π` is at most `2.61` on the window `(1, m₁]`, from `C₃(τ)/π ≤ 2.60`
and the bound near `m = 1` of `C_{mid,1}`. -/
theorem uyNearOne_le {m : ℝ} (h₀ : 1 < m) (h₁ : m ≤ uyNode1) :
    (shearVerticalOuterCost m + ENNReal.ofReal τ *
      (shearVerticalInnerCost + shearVerticalMidCost m)) / ENNReal.ofReal (Real.sqrt 2) /
        ENNReal.ofReal Real.pi ≤ ENNReal.ofReal uyY :=
  shearVerticalTerm_le_of_near_one (δ := uyNode1 - 1) (r := uyRoot0) (c := uySide0)
    (w := uySqrtTwoLow) τ_nonneg τ_le_τHigh piLow_lt_pi.le verticalResidualConstant_le
    (by decide +kernel) h₀ (by push_cast; linarith)

/-- The term of `C₄(τ)` over `π` is at most `2.61` on the window `[m₁, m₂]`. -/
theorem uyWindow1_le {m : ℝ} (h₀ : (uyNode1 : ℝ) ≤ m) (h₁ : m ≤ uyNode2) :
    (shearVerticalOuterCost m + ENNReal.ofReal τ *
      (shearVerticalInnerCost + shearVerticalMidCost m)) / ENNReal.ofReal (Real.sqrt 2) /
        ENNReal.ofReal Real.pi ≤ ENNReal.ofReal uyY :=
  shearVerticalTerm_le_of_window_near_one (δ := uyNode2 - 1) (r := uyRoot1) (c := uySide1)
    (w := uySqrtTwoLow) τ_nonneg τ_le_τHigh piLow_lt_pi.le pi_le_uyPiHigh uyOuterCost1_le
    uyInnerCost_le (by decide +kernel) h₀
    (lt_of_lt_of_le (by exact_mod_cast (by decide +kernel : (1 : ℚ) < uyNode1)) h₀)
    (by push_cast; linarith)

/-- The term of `C₄(τ)` over `π` is at most `2.61` on the window `[m₂, m₃]`. -/
theorem uyWindow2_le {m : ℝ} (h₀ : (uyNode2 : ℝ) ≤ m) (h₁ : m ≤ uyNode3) :
    (shearVerticalOuterCost m + ENNReal.ofReal τ *
      (shearVerticalInnerCost + shearVerticalMidCost m)) / ENNReal.ofReal (Real.sqrt 2) /
        ENNReal.ofReal Real.pi ≤ ENNReal.ofReal uyY :=
  shearVerticalTerm_le_of_window_near_one (δ := uyNode3 - 1) (r := uyRoot2) (c := uySide2)
    (w := uySqrtTwoLow) τ_nonneg τ_le_τHigh piLow_lt_pi.le pi_le_uyPiHigh uyOuterCost2_le
    uyInnerCost_le (by decide +kernel) h₀
    (lt_of_lt_of_le (by exact_mod_cast (by decide +kernel : (1 : ℚ) < uyNode2)) h₀)
    (by push_cast; linarith)

/-- The term of `C₄(τ)` over `π` is at most `2.61` on the window `[m₃, m₄]`. -/
theorem uyWindow3_le {m : ℝ} (h₀ : (uyNode3 : ℝ) ≤ m) (h₁ : m ≤ uyNode4) :
    (shearVerticalOuterCost m + ENNReal.ofReal τ *
      (shearVerticalInnerCost + shearVerticalMidCost m)) / ENNReal.ofReal (Real.sqrt 2) /
        ENNReal.ofReal Real.pi ≤ ENNReal.ofReal uyY :=
  shearVerticalTerm_le_of_window_near_one (δ := uyNode4 - 1) (r := uyRoot3) (c := uySide3)
    (w := uySqrtTwoLow) τ_nonneg τ_le_τHigh piLow_lt_pi.le pi_le_uyPiHigh uyOuterCost3_le
    uyInnerCost_le (by decide +kernel) h₀
    (lt_of_lt_of_le (by exact_mod_cast (by decide +kernel : (1 : ℚ) < uyNode3)) h₀)
    (by push_cast; linarith)

/-- The term of `C₄(τ)` over `π` is at most `2.61` on the window `[m₄, m₅]`. -/
theorem uyWindow4_le {m : ℝ} (h₀ : (uyNode4 : ℝ) ≤ m) (h₁ : m ≤ uyNode5) :
    (shearVerticalOuterCost m + ENNReal.ofReal τ *
      (shearVerticalInnerCost + shearVerticalMidCost m)) / ENNReal.ofReal (Real.sqrt 2) /
        ENNReal.ofReal Real.pi ≤ ENNReal.ofReal uyY :=
  shearVerticalTerm_le_of_window_near_one (δ := uyNode5 - 1) (r := uyRoot4) (c := uySide4)
    (w := uySqrtTwoLow) τ_nonneg τ_le_τHigh piLow_lt_pi.le pi_le_uyPiHigh uyOuterCost4_le
    uyInnerCost_le (by decide +kernel) h₀
    (lt_of_lt_of_le (by exact_mod_cast (by decide +kernel : (1 : ℚ) < uyNode4)) h₀)
    (by push_cast; linarith)

/-- **The windows of `C₄(τ)` near `m = 1`**: the term of `C₄(τ)` over `π` is at most `2.61` for
`1.001 ≤ m ≤ 1.338749`. -/
theorem uyWindows_le {m : ℝ} (h₀ : (uyNode1 : ℝ) ≤ m) (h₁ : m ≤ uyNode5) :
    (shearVerticalOuterCost m + ENNReal.ofReal τ *
      (shearVerticalInnerCost + shearVerticalMidCost m)) / ENNReal.ofReal (Real.sqrt 2) /
        ENNReal.ofReal Real.pi ≤ ENNReal.ofReal uyY := by
  rcases le_total m uyNode2 with h2 | h2
  · exact uyWindow1_le h₀ h2
  rcases le_total m uyNode3 with h3 | h3
  · exact uyWindow2_le h2 h3
  rcases le_total m uyNode4 with h4 | h4
  · exact uyWindow3_le h3 h4
  · exact uyWindow4_le h4 h₁

/-- **`C₄(τ)` near `m = 1`**: the term of `C₄(τ)` over `π` is at most `2.61` for
`1 < m ≤ 1.338749`. -/
theorem uyTerm_le_of_le_node5 {m : ℝ} (h₀ : 1 < m) (h₁ : m ≤ uyNode5) :
    (shearVerticalOuterCost m + ENNReal.ofReal τ *
      (shearVerticalInnerCost + shearVerticalMidCost m)) / ENNReal.ofReal (Real.sqrt 2) /
        ENNReal.ofReal Real.pi ≤ ENNReal.ofReal uyY := by
  rcases le_total m uyNode1 with h | h
  · exact uyNearOne_le h₀ h
  · exact uyWindows_le h h₁

end HolderConstants
