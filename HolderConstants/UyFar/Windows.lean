/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import HolderConstants.UyFar.Outer
import HolderConstants.UyFar.Data.Column
import HolderConstants.Uy.Windows
import Upstream.PDEAtlas.Fluid.Incompressible.HalfPlane.SharpHolder.ShearVerticalColumns
import HolderConstants.UyFar.Data.Closed

/-!
# `C₄(τ)/π ≤ 2.61`

The constant `C₄(τ)` of Part I, Lemma 3.5 (the estimate of `u_y` in `y`, `shearVerticalConstant`)
satisfies `C₄(τ)/π ≤ 2.61` at the exact `τ`. For `1 < m ≤ 1.338749` this is
`uyTerm_le_of_le_node5`. For `m ≥ 1.338749` the windows `[m_j, m_{j+1}]`, `j = 1, 2, 3`, and the
last window `m ≥ m4` of `HolderConstants.UyFar.Data.Rule` bound the term
`(C_out(m) + τ (C_in + C_{mid,1}(m)))/√2` by `C_out(m_j)` from the outer walk from `m_j`
(`uyFarOuter1_walk`, ..., `uyFarOuter4_walk`), `C_in ≤ uyInnerBound` and the closed column bounds
`shearColumnWindowBound κ_j m_{j+1}` and `shearColumnTailBound κ₄` of `C_{mid,1}`; the closed
checks of `HolderConstants.UyFar.Data.Closed` (FloatLib's `interval`, in `√`, `arctan`, `log` and
`π`) compare them with `2.61 √2 π`.

## Main results

* `uyFarOuterCost1_le`, ..., `uyFarOuterCost4_le`: `C_out(m_j)` from the outer walks.
* `uyFarWindow1_le`, `uyFarWindow2_le`, `uyFarWindow3_le`, `uyFarTail_le`: the bound `2.61` of the
  terms of the windows.
* `shearVerticalConstant_div_pi_le`: `C₄(τ)/π ≤ 2.61`.
-/

open IncompressibleFlow.SharpHolder PDE.Analysis

namespace HolderConstants

/-- `C_out(m1)` from the outer walk from `m1`. -/
theorem uyFarOuterCost1_le : shearVerticalOuterCost uyNode5 ≤
    ENNReal.ofReal (uyOuterBound uyFarOuter1Sum) :=
  shearVerticalOuterCost_le_rat_of_walk (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) uyFarOuter1_walk

/-- `C_out(m2)` from the outer walk from `m2`. -/
theorem uyFarOuterCost2_le : shearVerticalOuterCost uyFarNode2 ≤
    ENNReal.ofReal (uyOuterBound uyFarOuter2Sum) :=
  shearVerticalOuterCost_le_rat_of_walk (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) uyFarOuter2_walk

/-- `C_out(m3)` from the outer walk from `m3`. -/
theorem uyFarOuterCost3_le : shearVerticalOuterCost uyFarNode3 ≤
    ENNReal.ofReal (uyOuterBound uyFarOuter3Sum) :=
  shearVerticalOuterCost_le_rat_of_walk (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) uyFarOuter3_walk

/-- `C_out(m4)` from the outer walk from `m4`. -/
theorem uyFarOuterCost4_le : shearVerticalOuterCost uyFarNode4 ≤
    ENNReal.ofReal (uyOuterBound uyFarOuter4Sum) :=
  shearVerticalOuterCost_le_rat_of_walk (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) uyFarOuter4_walk

/-- The term of `C₄(τ)` over `π` is at most `2.61` on a window whose middle cost is `c`, from
`C_out(m₀) ≤ uyOuterBound N`, `c ≤ M` and the closed check of
`HolderConstants.UyFar.Data.Closed`. -/
theorem uyFarWindow_le {m₀ M : ℝ} {c : ENNReal} {N : ℤ} (hN : (0 : ℝ) ≤ uyOuterBound N)
    (hM : 0 ≤ M) (hout : shearVerticalOuterCost m₀ ≤ ENNReal.ofReal (uyOuterBound N))
    (hcol : c ≤ ENNReal.ofReal M)
    (hcheck : (uyOuterBound N : ℝ) + τHigh * (uyInnerBound + M) ≤ uyY * Real.sqrt 2 * Real.pi) :
    (shearVerticalOuterCost m₀ + ENNReal.ofReal τ * (shearVerticalInnerCost + c)) /
        ENNReal.ofReal (Real.sqrt 2) / ENNReal.ofReal Real.pi ≤ ENNReal.ofReal uyY := by
  have hC : (0 : ℝ) ≤ uyInnerBound := by
    exact_mod_cast (by decide +kernel : (0 : ℚ) ≤ uyInnerBound)
  refine shearVerticalTerm_div_pi_le_of_bounds τ_nonneg hN hC hM hout uyInnerCost_le hcol ?_
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right τ_le_τHigh
    (add_nonneg hC hM))) hcheck

/-- The term of `C₄(τ)` over `π` is at most `2.61` on the window `[m1, m2]`. -/
theorem uyFarWindow1_le :
    (shearVerticalOuterCost uyNode5 + ENNReal.ofReal τ *
      (shearVerticalInnerCost + shearVerticalWindowCost uyNode5 uyFarNode2)) /
        ENNReal.ofReal (Real.sqrt 2) / ENNReal.ofReal Real.pi ≤ ENNReal.ofReal uyY := by
  have hm₀ : (1 : ℝ) < uyNode5 := by exact_mod_cast (by decide +kernel : 1 < uyNode5)
  have hm : (uyNode5 : ℝ) ≤ uyFarNode2 := by
    exact_mod_cast (by decide +kernel : uyNode5 ≤ uyFarNode2)
  have hκ : (0 : ℝ) < uyFarKappa1 := by exact_mod_cast (by decide +kernel : (0 : ℚ) < uyFarKappa1)
  have hκm : 1 + (uyFarKappa1 : ℝ) ≤ uyFarNode2 := (one_add_lt_of_cut hm₀ hκ (by
    exact_mod_cast (by decide +kernel :
      2 * uyFarKappa1 ^ 3 + uyFarKappa1 ^ 2 + 2 * uyFarKappa1 ≤ uyNode5 ^ 2 - 1))).le.trans hm
  exact uyFarWindow_le
    (by exact_mod_cast (by decide +kernel : (0 : ℚ) ≤ uyOuterBound uyFarOuter1Sum))
    (shearColumnWindowBound_nonneg hκ hκm) uyFarOuterCost1_le
    (shearVerticalWindowCost_le_columns hm₀ hm hκ
      (by exact_mod_cast (by decide +kernel :
        (uyNode5 ^ 2 + 3) * uyFarKappa1 ≤ 2 * (uyNode5 ^ 2 - 1)))
      (by exact_mod_cast (by decide +kernel :
        2 * uyFarKappa1 ^ 3 + uyFarKappa1 ^ 2 + 2 * uyFarKappa1 ≤ uyNode5 ^ 2 - 1)))
    uyFarWindow1_check

/-- The term of `C₄(τ)` over `π` is at most `2.61` on the window `[m2, m3]`. -/
theorem uyFarWindow2_le :
    (shearVerticalOuterCost uyFarNode2 + ENNReal.ofReal τ *
      (shearVerticalInnerCost + shearVerticalWindowCost uyFarNode2 uyFarNode3)) /
        ENNReal.ofReal (Real.sqrt 2) / ENNReal.ofReal Real.pi ≤ ENNReal.ofReal uyY := by
  have hm₀ : (1 : ℝ) < uyFarNode2 := by exact_mod_cast (by decide +kernel : 1 < uyFarNode2)
  have hm : (uyFarNode2 : ℝ) ≤ uyFarNode3 := by
    exact_mod_cast (by decide +kernel : uyFarNode2 ≤ uyFarNode3)
  have hκ : (0 : ℝ) < uyFarKappa2 := by exact_mod_cast (by decide +kernel : (0 : ℚ) < uyFarKappa2)
  have hκm : 1 + (uyFarKappa2 : ℝ) ≤ uyFarNode3 := (one_add_lt_of_cut hm₀ hκ (by
    exact_mod_cast (by decide +kernel :
      2 * uyFarKappa2 ^ 3 + uyFarKappa2 ^ 2 + 2 * uyFarKappa2 ≤ uyFarNode2 ^ 2 - 1))).le.trans hm
  exact uyFarWindow_le
    (by exact_mod_cast (by decide +kernel : (0 : ℚ) ≤ uyOuterBound uyFarOuter2Sum))
    (shearColumnWindowBound_nonneg hκ hκm) uyFarOuterCost2_le
    (shearVerticalWindowCost_le_columns hm₀ hm hκ
      (by exact_mod_cast (by decide +kernel :
        (uyFarNode2 ^ 2 + 3) * uyFarKappa2 ≤ 2 * (uyFarNode2 ^ 2 - 1)))
      (by exact_mod_cast (by decide +kernel :
        2 * uyFarKappa2 ^ 3 + uyFarKappa2 ^ 2 + 2 * uyFarKappa2 ≤ uyFarNode2 ^ 2 - 1)))
    uyFarWindow2_check

/-- The term of `C₄(τ)` over `π` is at most `2.61` on the window `[m3, m4]`. -/
theorem uyFarWindow3_le :
    (shearVerticalOuterCost uyFarNode3 + ENNReal.ofReal τ *
      (shearVerticalInnerCost + shearVerticalWindowCost uyFarNode3 uyFarNode4)) /
        ENNReal.ofReal (Real.sqrt 2) / ENNReal.ofReal Real.pi ≤ ENNReal.ofReal uyY := by
  have hm₀ : (1 : ℝ) < uyFarNode3 := by exact_mod_cast (by decide +kernel : 1 < uyFarNode3)
  have hm : (uyFarNode3 : ℝ) ≤ uyFarNode4 := by
    exact_mod_cast (by decide +kernel : uyFarNode3 ≤ uyFarNode4)
  have hκ : (0 : ℝ) < uyFarKappa3 := by exact_mod_cast (by decide +kernel : (0 : ℚ) < uyFarKappa3)
  have hκm : 1 + (uyFarKappa3 : ℝ) ≤ uyFarNode4 := (one_add_lt_of_cut hm₀ hκ (by
    exact_mod_cast (by decide +kernel :
      2 * uyFarKappa3 ^ 3 + uyFarKappa3 ^ 2 + 2 * uyFarKappa3 ≤ uyFarNode3 ^ 2 - 1))).le.trans hm
  exact uyFarWindow_le
    (by exact_mod_cast (by decide +kernel : (0 : ℚ) ≤ uyOuterBound uyFarOuter3Sum))
    (shearColumnWindowBound_nonneg hκ hκm) uyFarOuterCost3_le
    (shearVerticalWindowCost_le_columns hm₀ hm hκ
      (by exact_mod_cast (by decide +kernel :
        (uyFarNode3 ^ 2 + 3) * uyFarKappa3 ≤ 2 * (uyFarNode3 ^ 2 - 1)))
      (by exact_mod_cast (by decide +kernel :
        2 * uyFarKappa3 ^ 3 + uyFarKappa3 ^ 2 + 2 * uyFarKappa3 ≤ uyFarNode3 ^ 2 - 1)))
    uyFarWindow3_check

/-- The term of `C₄(τ)` over `π` is at most `2.61` on the last window `m ≥ m4`. -/
theorem uyFarTail_le :
    (shearVerticalOuterCost uyFarNode4 + ENNReal.ofReal τ *
      (shearVerticalInnerCost + shearVerticalTailCost uyFarNode4)) /
        ENNReal.ofReal (Real.sqrt 2) / ENNReal.ofReal Real.pi ≤ ENNReal.ofReal uyY := by
  have hκ : (0 : ℝ) < uyFarKappa4 := by exact_mod_cast (by decide +kernel : (0 : ℚ) < uyFarKappa4)
  exact uyFarWindow_le
    (by exact_mod_cast (by decide +kernel : (0 : ℚ) ≤ uyOuterBound uyFarOuter4Sum))
    (shearColumnTailBound_nonneg hκ) uyFarOuterCost4_le (shearVerticalTailCost_le_columns
      (by exact_mod_cast (by decide +kernel : 1 < uyFarNode4)) hκ
      (by exact_mod_cast (by decide +kernel :
        (uyFarNode4 ^ 2 + 3) * uyFarKappa4 ≤ 2 * (uyFarNode4 ^ 2 - 1)))
      (by exact_mod_cast (by decide +kernel :
        2 * uyFarKappa4 ^ 3 + uyFarKappa4 ^ 2 + 2 * uyFarKappa4 ≤ uyFarNode4 ^ 2 - 1)))
    uyFarTail_check

/-- The nodes `m1, …, m4` of the windows of `C₄(τ)` for `m ≥ 1.338749`, as a mesh. -/
def uyFarNode : ℕ → ℚ
  | 0 => uyNode5
  | 1 => uyFarNode2
  | 2 => uyFarNode3
  | _ => uyFarNode4

/-- **`C₄(τ)/π ≤ 2.61`** (Part I, Lemma 3.5 for `u_y`), at the exact `τ`. -/
theorem shearVerticalConstant_div_pi_le :
    shearVerticalConstant τ / ENNReal.ofReal Real.pi ≤ ENNReal.ofReal uyY := by
  have hπ0 : ENNReal.ofReal Real.pi ≠ 0 := by simpa using Real.pi_pos
  have hπ : ENNReal.ofReal Real.pi ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [ENNReal.div_le_iff hπ0 hπ]
  refine shearVerticalConstant_le_of_windows τ (w := fun i ↦ (uyFarNode i : ℝ)) (n := 3)
    (fun m hm hm0 ↦ (ENNReal.div_le_iff hπ0 hπ).1 (uyTerm_le_of_le_node5 hm hm0))
    (fun i hi ↦ ?_) ((ENNReal.div_le_iff hπ0 hπ).1 uyFarTail_le)
  refine (ENNReal.div_le_iff hπ0 hπ).1 ?_
  interval_cases i
  · exact uyFarWindow1_le
  · exact uyFarWindow2_le
  · exact uyFarWindow3_le

end HolderConstants
