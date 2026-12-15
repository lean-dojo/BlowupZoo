/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import HolderConstants.Constants
import HolderConstants.Uy.Data.Window
import HolderConstants.UyFar.Data.Rule
import HolderConstants.UyFar.Data.Column
import HolderConstants.UyFar.Data.Outer1
import HolderConstants.UyFar.Data.Outer2
import HolderConstants.UyFar.Data.Outer3
import HolderConstants.UyFar.Data.Outer4
import Upstream.PDEAtlas.Fluid.Incompressible.HalfPlane.SharpHolder.ShearVerticalColumns
import FloatLib.Tactic.Interval

/-!
# The closed checks of the windows of `C₄(τ)` for `m ≥ 1.338749`

On each window `[m_j, m_{j+1}]`, `j = 1, 2, 3`, and on the last window `m ≥ m4` of `C₄(τ)`
(Part I, Lemma 3.5 for `u_y`), the bound `uyOuterBound N_j` of `C_out(m_j)` from the outer walk,
`τHigh ≥ τ`, `uyInnerBound ≥ C_in` and the closed column bound of `C_{mid,1}` give at most
`2.61 √2 π`. The checks are FloatLib's `interval` on the values of the constants, in `√`, `arctan`,
`log` and `π`; they are certificate data of the windows, so the module is data for
`#check_constants`.
-/

open IncompressibleFlow.SharpHolder

namespace HolderConstants

/-- The closed check of the window `[m1, m2]` of `C₄(τ)`. -/
theorem uyFarWindow1_check :
    (uyOuterBound uyFarOuter1Sum : ℝ) + τHigh * (uyInnerBound +
      shearColumnWindowBound uyFarKappa1 uyFarNode2) ≤ uyY * Real.sqrt 2 * Real.pi := by
  unfold shearColumnWindowBound shearTransportPrimitive shearRemainderPrimitive
  simp only [uyOuterBound, uyFarOuter1Sum, uyInnerBound, τHigh, uyY, uyFarKappa1, uyFarNode2,
    verticalHighRoot]
  push_cast
  interval

/-- The closed check of the window `[m2, m3]` of `C₄(τ)`. -/
theorem uyFarWindow2_check :
    (uyOuterBound uyFarOuter2Sum : ℝ) + τHigh * (uyInnerBound +
      shearColumnWindowBound uyFarKappa2 uyFarNode3) ≤ uyY * Real.sqrt 2 * Real.pi := by
  unfold shearColumnWindowBound shearTransportPrimitive shearRemainderPrimitive
  simp only [uyOuterBound, uyFarOuter2Sum, uyInnerBound, τHigh, uyY, uyFarKappa2, uyFarNode3,
    verticalHighRoot]
  push_cast
  interval

/-- The closed check of the window `[m3, m4]` of `C₄(τ)`. -/
theorem uyFarWindow3_check :
    (uyOuterBound uyFarOuter3Sum : ℝ) + τHigh * (uyInnerBound +
      shearColumnWindowBound uyFarKappa3 uyFarNode4) ≤ uyY * Real.sqrt 2 * Real.pi := by
  unfold shearColumnWindowBound shearTransportPrimitive shearRemainderPrimitive
  simp only [uyOuterBound, uyFarOuter3Sum, uyInnerBound, τHigh, uyY, uyFarKappa3, uyFarNode4,
    verticalHighRoot]
  push_cast
  interval

/-- The closed check of the last window `m ≥ m4` of `C₄(τ)`. -/
theorem uyFarTail_check :
    (uyOuterBound uyFarOuter4Sum : ℝ) + τHigh * (uyInnerBound +
      shearColumnTailBound uyFarKappa4) ≤ uyY * Real.sqrt 2 * Real.pi := by
  unfold shearColumnTailBound shearRemainderPrimitive
  simp only [uyOuterBound, uyFarOuter4Sum, uyInnerBound, τHigh, uyY, uyFarKappa4,
    verticalHighRoot]
  push_cast
  interval

end HolderConstants
