/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.SteerCharts

/-!
# Tilt bounds in the blend boxes

`rbcCTiltBound` is the bound on the tilt of each layer during the blend of a later stage: the
assumed top tilt band for the newest layer, and the tilt of the layer below plus the older tilt sum
for the others. In the assumed blend boxes every tilt is bounded by it, and under the chart budget
`BlendChartBudgetA` the bound is below `π/2`.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace RecoverBCompactChartsAux

open Protocol Protocol.StageSetup BoxesGeneric OldStrainState SteerCharts

/-- The tilt bound of layer `i` in the blend: `phiTopVarpiA varpi + phiTopSA tiltScale` for the
newest layer and `phiPrevA tiltScale + oldTiltSumB` for the others. -/
@[expose]
def rbcCTiltBound (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ) (i : Fin (j + 1)) : ℝ :=
  if i.val = j then c.phiTopVarpiA * varpiAt pd j + c.phiTopSA * tiltScaleAt pd j
  else c.phiPrevA * tiltScaleAt pd j + BlendRates.oldTiltSumB c pd j i

/-- A state in the assumed blend boxes has every tilt bounded by `rbcCTiltBound`. -/
private theorem rbc_c_tilt_abs_state {c : BlendBoxConsts} {pd : ProtocolData} {j : ℕ} (hj : 1 ≤ j)
    (hlo : 0 ≤ c.carried.vthOldLoA) (hsc : ∀ l : ℕ, l ≤ j → 0 ≤ tiltScaleAt pd l)
    {y : StageState (j + 1)} (hass : (blendBoxes c pd j).InAssumed y) (i : Fin (j + 1)) :
    |tiltIdx (setupAt pd j).P y i| ≤ rbcCTiltBound c pd j i := by
  set P := (setupAt pd j).P
  unfold rbcCTiltBound
  by_cases htop : i.val = j
  · rw [ite_eq_left htop]
    have hi : i = Fin.last j := Fin.ext (by simpa using htop)
    subst hi
    have h := bound_of_inAssumed_blend hass (spec_phiTopB_mem c pd j)
    exact abs_le.2 h
  · rw [ite_eq_right htop]
    have hk : i ≤ prevIdx j := by
      have := i.isLt
      simp only [Fin.le_def, prevIdx]
      omega
    have hprev := bound_of_inAssumed_blend hass (spec_phiPrevB_mem c pd j)
    have habs : |BoxesGrowth.tiltChart P y (prevIdx j)| ≤ c.phiPrevA * tiltScaleAt pd j :=
      abs_le.2 hprev
    have hwin : ∀ l : Fin (j + 1), i < l → l ≤ prevIdx j →
        0 ≤ BoxesGrowth.relTilt P y l ∧
          BoxesGrowth.relTilt P y l ≤ c.carried.vthOldHiA * tiltScaleAt pd l := by
      intro l hkl hlp
      have hl0 : 0 < l.val := lt_of_le_of_lt (Nat.zero_le _) hkl
      have hlj : l.val < j := by
        have := hlp; simp only [Fin.le_def, prevIdx] at this; omega
      have hmem := spec_varthetaAll_mem_blend c pd j ⟨l.val, hlj⟩
      have hb2 := bound_of_inAssumed_blend hass hmem
      have hcast : (⟨l.val, hlj⟩ : Fin j).castSucc = l := Fin.ext rfl
      simp only [specVarthetaAll, hcast] at hb2
      rw [relTilt_eq_varthetaIdx P y l hl0]
      exact ⟨le_trans (mul_nonneg hlo (hsc l.val (by omega))) hb2.1, hb2.2⟩
    have hθ := abs_thetaIdx_le P y i (prevIdx j) hk
      (hi := fun l ↦ c.carried.vthOldHiA * tiltScaleAt pd l) hwin
    have hdecomp : tiltIdx P y i =
        BoxesGrowth.tiltChart P y (prevIdx j) - thetaIdx P y i (prevIdx j) := by
      unfold thetaIdx; simp only [tiltChart_eq_tiltIdx]; ring
    rw [hdecomp]
    calc |BoxesGrowth.tiltChart P y (prevIdx j) - thetaIdx P y i (prevIdx j)|
        ≤ |BoxesGrowth.tiltChart P y (prevIdx j)| + |thetaIdx P y i (prevIdx j)| := abs_sub _ _
      _ ≤ c.phiPrevA * tiltScaleAt pd j + BlendRates.oldTiltSumB c pd j i := add_le_add habs hθ.2

/-- Along a run in the assumed blend boxes, every tilt stays bounded by `rbcCTiltBound`. -/
private theorem rbc_c_tilt_abs {c : BlendBoxConsts} {pd : ProtocolData} {j : ℕ} (hj : 1 ≤ j)
    (hlo : 0 ≤ c.carried.vthOldLoA) (hsc : ∀ l : ℕ, l ≤ j → 0 ≤ tiltScaleAt pd l)
    {a b : ℝ} {x : ℝ → StageState (j + 1)}
    (hass : ∀ t ∈ Icc a b, (blendBoxes c pd j).InAssumed (x t)) :
    ∀ t ∈ Icc a b, ∀ i : Fin (j + 1),
      |tiltIdx (setupAt pd j).P (x t) i| ≤ rbcCTiltBound c pd j i :=
  fun t ht i ↦ rbc_c_tilt_abs_state hj hlo hsc (hass t ht) i

/-- The same tilt bound along a run, with the sign conditions taken from the chart budget. -/
theorem rbc_c_tilt_abs_of_budget {c : BlendBoxConsts} {pd : ProtocolData} {j : ℕ} (hj : 1 ≤ j)
    (hb : BlendChartBudgetA c pd j) {a b : ℝ} {x : ℝ → StageState (j + 1)}
    (hass : ∀ t ∈ Icc a b, (blendBoxes c pd j).InAssumed (x t)) :
    ∀ t ∈ Icc a b, ∀ i : Fin (j + 1),
      |tiltIdx (setupAt pd j).P (x t) i| ≤ rbcCTiltBound c pd j i :=
  rbc_c_tilt_abs hj hb.vthOldLo_nonneg hb.scale_nonneg hass

/-- Under the chart budget every tilt bound is below `π/2`. -/
theorem rbc_c_tiltBound_lt_of_budget {c : BlendBoxConsts} {pd : ProtocolData} {j : ℕ}
    (hb : BlendChartBudgetA c pd j) (i : Fin (j + 1)) :
    rbcCTiltBound c pd j i < Real.pi / 2 := by
  unfold rbcCTiltBound
  by_cases htop : i.val = j
  · rw [ite_eq_left htop]; exact hb.top_lt
  · rw [ite_eq_right htop]
    have hk : i ≤ prevIdx j := by
      have := i.isLt
      simp only [Fin.le_def, prevIdx]
      omega
    exact hb.tilt_lt i hk

end RecoverBCompactChartsAux
end StageAux
end Skeleton
end AffineCore
