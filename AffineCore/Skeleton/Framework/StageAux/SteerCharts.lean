/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Along

public import AffineCore.Skeleton.Framework.StageAux.OldStrainState
public import AffineCore.Skeleton.Framework.StageAux.BlendRates

/-!
# The tilt charts stay valid in the blend and the steer

Each covector is read in the chart `tiltChart`, its tilt angle, which is a valid coordinate while
the vertical component of the covector is positive. The chart of a layer at or below the previous
one is the previous chart plus the relative tilts of the layers in between, so a budget on these
windows keeps every chart below `π / 2` in size. Along a run whose charts stay below `π / 2`, no
vertical component can change sign (`charts_persist_of_abs_lt`).

The budgets `SteerChartBudget`, `BlendChartBudgetR` and `BlendChartBudgetA` are these conditions for
the assumed steer boxes, the recovered blend boxes and the assumed blend boxes, and
`charts_persist_steer`, `charts_persist_blend` and `charts_persist_blend_assumed` give the
persistence of positive vertical components along a run in each kind of box.
-/

public section

noncomputable section

open Set BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace SteerCharts

open Protocol Protocol.StageSetup BoxesGeneric OldStrainState

/-- The budget of old relative tilts above layer `k` in the steer: the sum of `vthOldHiA s_l` over
the layers `l` with `k < l ≤ j - 1`. -/
@[expose] def oldTiltSumS (c : SteerBoxConsts) (pd : ProtocolData) (j : ℕ) (k : Fin (j + 1)) : ℝ :=
  ∑ l : Fin (j + 1), if k < l ∧ l ≤ prevIdx j then c.carried.vthOldHiA * tiltScaleAt pd l else 0

/-- The chart budget of the steer boxes: nonnegative windows and tilt scales, every chart at or
below the previous index within `phiPrevA ϖ_j + oldTiltSumS < π / 2`, and the top chart within
`phiTopVarpiA ϖ_j + phiTopSA s_j < π / 2`. -/
structure SteerChartBudget (c : SteerBoxConsts) (pd : ProtocolData) (j : ℕ) : Prop where
  /-- The lower window of the old relative tilts is nonnegative. -/
  vthOldLo_nonneg : 0 ≤ c.carried.vthOldLoA
  /-- The tilt scales up to stage `j` are nonnegative. -/
  scale_nonneg : ∀ l : ℕ, l ≤ j → 0 ≤ tiltScaleAt pd l
  /-- The charts at or below the previous index stay within budget. -/
  tilt_lt : ∀ k : Fin (j + 1), k ≤ prevIdx j →
    c.phiPrevA * varpiAt pd j + oldTiltSumS c pd j k < Real.pi / 2
  /-- The top chart stays within budget. -/
  top_lt : c.phiTopVarpiA * varpiAt pd j + c.phiTopSA * tiltScaleAt pd j < Real.pi / 2

/-- For a layer above the first, the relative tilt `BoxesGrowth.relTilt` is `varthetaIdx`. -/
theorem relTilt_eq_varthetaIdx {j : ℕ} (P : Planting (j + 1)) (y : StageState (j + 1))
    (l : Fin (j + 1)) (hl : 0 < l.val) : BoxesGrowth.relTilt P y l = varthetaIdx P y l := by
  unfold BoxesGrowth.relTilt varthetaIdx BoxesGrowth.tiltChart tiltIdx
  rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  rfl

/-- The chart `BoxesGrowth.tiltChart` is `tiltIdx`. -/
theorem tiltChart_eq_tiltIdx {j : ℕ} (P : Planting (j + 1)) (y : StageState (j + 1))
    (l : Fin (j + 1)) : BoxesGrowth.tiltChart P y l = tiltIdx P y l := by rfl

/-- A chart at or below the previous index has size below `π / 2` once the previous chart is at
most `A`, every old relative tilt lies in its window and the budget stays below `π / 2`. -/
private theorem abs_tiltChart_lt_of_windows {pd : ProtocolData} {j : ℕ} {y : StageState (j + 1)}
    {A lo hi : ℝ} (hlo : 0 ≤ lo) (hs : ∀ l : ℕ, l ≤ j → 0 ≤ tiltScaleAt pd l)
    (hprev : |BoxesGrowth.tiltChart (setupAt pd j).P y (prevIdx j)| ≤ A)
    (hold : ∀ l : Fin j, lo * tiltScaleAt pd l ≤ varthetaIdx (setupAt pd j).P y l.castSucc ∧
      varthetaIdx (setupAt pd j).P y l.castSucc ≤ hi * tiltScaleAt pd l)
    (k : Fin (j + 1)) (hk : k ≤ prevIdx j)
    (hlt : A + ∑ l : Fin (j + 1), (if k < l ∧ l ≤ prevIdx j then hi * tiltScaleAt pd l else 0) <
      Real.pi / 2) :
    |BoxesGrowth.tiltChart (setupAt pd j).P y k| < Real.pi / 2 := by
  set P := (setupAt pd j).P
  have hwin : ∀ l : Fin (j + 1), k < l → l ≤ prevIdx j →
      0 ≤ BoxesGrowth.relTilt P y l ∧ BoxesGrowth.relTilt P y l ≤ hi * tiltScaleAt pd l := by
    intro l hkl hlp
    have hl0 : 0 < l.val := lt_of_le_of_lt (Nat.zero_le _) hkl
    have hlj : l.val < j := by
      have := hlp; simp only [Fin.le_def, prevIdx] at this; omega
    have hb2 := hold ⟨l.val, hlj⟩
    have hcast : (⟨l.val, hlj⟩ : Fin j).castSucc = l := Fin.ext rfl
    simp only [hcast] at hb2
    rw [relTilt_eq_varthetaIdx P y l hl0]
    exact ⟨le_trans (mul_nonneg hlo (hs l.val (by omega))) hb2.1, hb2.2⟩
  have hθ := abs_thetaIdx_le P y k (prevIdx j) hk (hi := fun l ↦ hi * tiltScaleAt pd l) hwin
  have hdecomp : BoxesGrowth.tiltChart P y k =
      BoxesGrowth.tiltChart P y (prevIdx j) - thetaIdx P y k (prevIdx j) := by
    unfold thetaIdx; ring
  rw [hdecomp]
  calc |BoxesGrowth.tiltChart P y (prevIdx j) - thetaIdx P y k (prevIdx j)|
      ≤ |BoxesGrowth.tiltChart P y (prevIdx j)| + |thetaIdx P y k (prevIdx j)| := abs_sub _ _
    _ ≤ A + _ := add_le_add hprev hθ.2
    _ < Real.pi / 2 := hlt

/-- Along a run where every chart has size below `π / 2`, the second entries of the charts keep
the sign they start with. -/
private theorem charts_persist_of_abs_lt {pd : ProtocolData} {j : ℕ} (hlen : 0 ≤ pd.th.lenLo)
    (hdet : 0 ≤ pd.th.detLo) {eta : ℝ → ℝ} {u : ℝ → StageState (j + 1) → ℝ} {a b : ℝ}
    {x : ℝ → StageState (j + 1)}
    (hx : ODE.SolvesOn (StageField.fieldWith eta (setupAt pd j).P u) ((setupAt pd j).U pd.th) a b x)
    (hprev : ∀ t ∈ Icc a b, ∀ k : Fin (j + 1), k ≤ prevIdx j →
      |BoxesGrowth.tiltChart (setupAt pd j).P (x t) k| < Real.pi / 2)
    (htop : ∀ t ∈ Icc a b, |BoxesGrowth.tiltChart (setupAt pd j).P (x t)
          (Fin.last j)| < Real.pi / 2)
    (h0 : ∀ k : Fin (j + 1), 0 < Readings.zeta (setupAt pd j).P (x a) k 1) :
    ∀ t ∈ Icc a b, ∀ k : Fin (j + 1), 0 < Readings.zeta (setupAt pd j).P (x t) k 1 := by
  intro t ht k
  have hdetI : ∀ s ∈ Icc a b, Mat2.det ((x s).M k) ≠ 0 := fun s hs ↦
    (hdet.trans_lt (hx.mem s hs k).1).ne'
  have hζc := Along.continuousOn_zeta hx k hdetI
  have hcont : ContinuousOn (fun s ↦ Readings.zeta (setupAt pd j).P (x s) k 1) (Icc a b) :=
    ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous).comp_continuousOn hζc
  have hz : ∀ s ∈ Icc a b, Readings.zeta (setupAt pd j).P (x s) k ≠ 0 := fun s hs ↦
    norm_pos_iff.1 (hlen.trans_lt (hx.mem s hs k).2.1)
  have hlt : ∀ s ∈ Icc a b, |BoxesGrowth.tiltChart (setupAt pd j).P (x s) k| < Real.pi / 2 := by
    intro s hs
    by_cases hk : k ≤ prevIdx j
    · exact hprev s hs k hk
    · have hkt : k = Fin.last j := by
        apply Fin.ext
        simp only [Fin.le_def, prevIdx, not_le] at hk
        have := k.isLt; simp [Fin.val_last]; omega
      rw [hkt]; exact htop s hs
  exact zeta2_pos_persist (setupAt pd j).P k hcont hz hlt (h0 k) t ht

/-- In the assumed steer boxes, under the steer chart budget, every chart at or below the previous
index has size below `π / 2`. -/
private theorem abs_tiltChart_lt_of_steerAssumed {c : SteerBoxConsts} {pd : ProtocolData} {j : ℕ}
    (hb : SteerChartBudget c pd j) {y : StageState (j + 1)}
    (hass : (steerBoxes c pd j).InAssumed y) (k : Fin (j + 1)) (hk : k ≤ prevIdx j) :
    |BoxesGrowth.tiltChart (setupAt pd j).P y k| < Real.pi / 2 :=
  abs_tiltChart_lt_of_windows hb.vthOldLo_nonneg hb.scale_nonneg
    (abs_le.2 (bound_of_inAssumed_steer hass (spec_phiPrevS_mem c pd j)))
    (fun l ↦ (bound_of_inAssumed_steer hass (spec_varthetaAll_mem_steer c pd j l) :)) k hk
    (hb.tilt_lt k hk)

/-- In the assumed steer boxes, under the steer chart budget, the top chart has size below
`π / 2`. -/
private theorem abs_tiltChart_top_lt_of_steerAssumed {c : SteerBoxConsts} {pd : ProtocolData}
    {j : ℕ} (hb : SteerChartBudget c pd j) {y : StageState (j + 1)}
    (hass : (steerBoxes c pd j).InAssumed y) :
    |BoxesGrowth.tiltChart (setupAt pd j).P y (Fin.last j)| < Real.pi / 2 := by
  have h := bound_of_inAssumed_steer hass (spec_phiTopS_mem c pd j)
  exact lt_of_le_of_lt (abs_le.2 h) hb.top_lt

/-- Along a run in the assumed steer boxes, under the steer chart budget, the vertical components of
all covectors stay positive if they start positive. -/
theorem charts_persist_steer {c : SteerBoxConsts} {pd : ProtocolData} {j : ℕ}
    (hb : SteerChartBudget c pd j) (hlen : 0 ≤ pd.th.lenLo) (hdet : 0 ≤ pd.th.detLo)
    {eta : ℝ → ℝ} {u : ℝ → StageState (j + 1) → ℝ} {a b : ℝ} {x : ℝ → StageState (j + 1)}
    (hx : ODE.SolvesOn (StageField.fieldWith eta (setupAt pd j).P u) ((setupAt pd j).U pd.th) a b x)
    (hass : ∀ t ∈ Icc a b, (steerBoxes c pd j).InAssumed (x t))
    (h0 : ∀ k : Fin (j + 1), 0 < Readings.zeta (setupAt pd j).P (x a) k 1) :
    ∀ t ∈ Icc a b, ∀ k : Fin (j + 1), 0 < Readings.zeta (setupAt pd j).P (x t) k 1 :=
  charts_persist_of_abs_lt hlen hdet hx
    (fun s hs k hk ↦ abs_tiltChart_lt_of_steerAssumed hb (hass s hs) k hk)
    (fun s hs ↦ abs_tiltChart_top_lt_of_steerAssumed hb (hass s hs)) h0

/-- The budget of old relative tilts above layer `k` in the recovered blend boxes: the sum of
`vthOldHiR s_l` over the layers `l` with `k < l ≤ j - 1`. -/
@[expose] def oldTiltSumBR (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ) (k : Fin (j + 1)) : ℝ :=
  ∑ l : Fin (j + 1), if k < l ∧ l ≤ prevIdx j then c.carried.vthOldHiR * tiltScaleAt pd l else 0

/-- The chart budget of the recovered blend boxes: nonnegative windows and tilt scales, every chart
at or below the previous index within `phiPrevR s_j + oldTiltSumBR < π / 2`, and the top window
`[phiTopLoR s_j, phiTopHiR s_j]` inside `(-π/2, π/2)`. -/
structure BlendChartBudgetR (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ) : Prop where
  /-- The recovered lower window of the old relative tilts is nonnegative. -/
  vthOldLo_nonneg : 0 ≤ c.carried.vthOldLoR
  /-- The tilt scales up to stage `j` are nonnegative. -/
  scale_nonneg : ∀ l : ℕ, l ≤ j → 0 ≤ tiltScaleAt pd l
  /-- The charts at or below the previous index stay within budget. -/
  tilt_lt : ∀ k : Fin (j + 1), k ≤ prevIdx j →
    c.phiPrevR * tiltScaleAt pd j + oldTiltSumBR c pd j k < Real.pi / 2
  /-- The top window stays above `-π/2`. -/
  top_lo : -(Real.pi / 2) < c.phiTopLoR * tiltScaleAt pd j
  /-- The top window stays below `π/2`. -/
  top_hi : c.phiTopHiR * tiltScaleAt pd j < Real.pi / 2

/-- A state in the recovered blend boxes has each listed observable within its recovered band. -/
theorem bound_of_inRecovered_blend {c : BlendBoxConsts} {pd : ProtocolData} {j : ℕ}
    {y : StageState (j + 1)} (h : (blendBoxes c pd j).InRecovered y) {b : Boxes.BoxSpec j}
    (hb : b ∈ blendList c pd j) : b.lo' ≤ b.f y ∧ b.f y ≤ b.hi' :=
  ((Boxes.ofList_inRecovered _ _ y).1 h).2 b hb

/-- In the recovered blend boxes, under the budget `BlendChartBudgetR`, every chart at or below the
previous index has size below `π / 2`. -/
private theorem abs_tiltChart_lt_of_blendRecovered {c : BlendBoxConsts} {pd : ProtocolData} {j : ℕ}
    (hb : BlendChartBudgetR c pd j) {y : StageState (j + 1)}
    (hrec : (blendBoxes c pd j).InRecovered y) (k : Fin (j + 1)) (hk : k ≤ prevIdx j) :
    |BoxesGrowth.tiltChart (setupAt pd j).P y k| < Real.pi / 2 :=
  abs_tiltChart_lt_of_windows hb.vthOldLo_nonneg hb.scale_nonneg
    (abs_le.2 (bound_of_inRecovered_blend hrec (spec_phiPrevB_mem c pd j)))
    (fun l ↦ (bound_of_inRecovered_blend hrec (spec_varthetaAll_mem_blend c pd j l) :)) k hk
    (hb.tilt_lt k hk)

/-- In the recovered blend boxes, under the budget `BlendChartBudgetR`, the top chart has size below
`π / 2`. -/
private theorem abs_tiltChart_top_lt_of_blendRecovered {c : BlendBoxConsts} {pd : ProtocolData}
    {j : ℕ} (hb : BlendChartBudgetR c pd j) {y : StageState (j + 1)}
    (hrec : (blendBoxes c pd j).InRecovered y) :
    |BoxesGrowth.tiltChart (setupAt pd j).P y (Fin.last j)| < Real.pi / 2 := by
  have h := bound_of_inRecovered_blend hrec (spec_phiTopB_mem c pd j)
  exact abs_lt.2 ⟨lt_of_lt_of_le hb.top_lo h.1, lt_of_le_of_lt h.2 hb.top_hi⟩

/-- Along a run in the recovered blend boxes, under `BlendChartBudgetR`, positive vertical
components of the covectors stay positive. -/
theorem charts_persist_blend {c : BlendBoxConsts} {pd : ProtocolData} {j : ℕ}
    (hb : BlendChartBudgetR c pd j) (hlen : 0 ≤ pd.th.lenLo) (hdet : 0 ≤ pd.th.detLo)
    {eta : ℝ → ℝ} {u : ℝ → StageState (j + 1) → ℝ} {a b : ℝ} {x : ℝ → StageState (j + 1)}
    (hx : ODE.SolvesOn (StageField.fieldWith eta (setupAt pd j).P u) ((setupAt pd j).U pd.th) a b x)
    (hrec : ∀ t ∈ Icc a b, (blendBoxes c pd j).InRecovered (x t))
    (h0 : ∀ k : Fin (j + 1), 0 < Readings.zeta (setupAt pd j).P (x a) k 1) :
    ∀ t ∈ Icc a b, ∀ k : Fin (j + 1), 0 < Readings.zeta (setupAt pd j).P (x t) k 1 :=
  charts_persist_of_abs_lt hlen hdet hx
    (fun s hs k hk ↦ abs_tiltChart_lt_of_blendRecovered hb (hrec s hs) k hk)
    (fun s hs ↦ abs_tiltChart_top_lt_of_blendRecovered hb (hrec s hs)) h0

/-- The chart budget of the assumed blend boxes: nonnegative windows and tilt scales, every chart at
or below the previous index within `phiPrevA s_j + oldTiltSumB < π / 2`, and the top chart within
`phiTopVarpiA ϖ_j + phiTopSA s_j < π / 2`. -/
structure BlendChartBudgetA (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ) : Prop where
  /-- The lower window of the old relative tilts is nonnegative. -/
  vthOldLo_nonneg : 0 ≤ c.carried.vthOldLoA
  /-- The tilt scales up to stage `j` are nonnegative. -/
  scale_nonneg : ∀ l : ℕ, l ≤ j → 0 ≤ tiltScaleAt pd l
  /-- The charts at or below the previous index stay within budget. -/
  tilt_lt : ∀ k : Fin (j + 1), k ≤ prevIdx j →
    c.phiPrevA * tiltScaleAt pd j + BlendRates.oldTiltSumB c pd j k < Real.pi / 2
  /-- The top chart stays within budget. -/
  top_lt : c.phiTopVarpiA * varpiAt pd j + c.phiTopSA * tiltScaleAt pd j < Real.pi / 2

/-- In the assumed blend boxes, under the budget `BlendChartBudgetA`, every chart at or below the
previous index has size below `π / 2`. -/
private theorem abs_tiltChart_lt_of_blendAssumed {c : BlendBoxConsts} {pd : ProtocolData} {j : ℕ}
    (hb : BlendChartBudgetA c pd j) {y : StageState (j + 1)}
    (hass : (blendBoxes c pd j).InAssumed y) (k : Fin (j + 1)) (hk : k ≤ prevIdx j) :
    |BoxesGrowth.tiltChart (setupAt pd j).P y k| < Real.pi / 2 :=
  abs_tiltChart_lt_of_windows hb.vthOldLo_nonneg hb.scale_nonneg
    (abs_le.2 (bound_of_inAssumed_blend hass (spec_phiPrevB_mem c pd j)))
    (fun l ↦ (bound_of_inAssumed_blend hass (spec_varthetaAll_mem_blend c pd j l) :)) k hk
    (hb.tilt_lt k hk)

/-- In the assumed blend boxes, under the budget `BlendChartBudgetA`, the top chart has size below
`π / 2`. -/
private theorem abs_tiltChart_top_lt_of_blendAssumed {c : BlendBoxConsts} {pd : ProtocolData}
    {j : ℕ} (hb : BlendChartBudgetA c pd j) {y : StageState (j + 1)}
    (hass : (blendBoxes c pd j).InAssumed y) :
    |BoxesGrowth.tiltChart (setupAt pd j).P y (Fin.last j)| < Real.pi / 2 := by
  have h := bound_of_inAssumed_blend hass (spec_phiTopB_mem c pd j)
  exact lt_of_le_of_lt (abs_le.2 h) hb.top_lt

/-- Along a run in the assumed blend boxes, under `BlendChartBudgetA`, positive vertical components
of the covectors stay positive. -/
theorem charts_persist_blend_assumed {c : BlendBoxConsts} {pd : ProtocolData} {j : ℕ}
    (hb : BlendChartBudgetA c pd j) (hlen : 0 ≤ pd.th.lenLo) (hdet : 0 ≤ pd.th.detLo)
    {eta : ℝ → ℝ} {u : ℝ → StageState (j + 1) → ℝ} {a b : ℝ} {x : ℝ → StageState (j + 1)}
    (hx : ODE.SolvesOn (StageField.fieldWith eta (setupAt pd j).P u) ((setupAt pd j).U pd.th) a b x)
    (hass : ∀ t ∈ Icc a b, (blendBoxes c pd j).InAssumed (x t))
    (h0 : ∀ k : Fin (j + 1), 0 < Readings.zeta (setupAt pd j).P (x a) k 1) :
    ∀ t ∈ Icc a b, ∀ k : Fin (j + 1), 0 < Readings.zeta (setupAt pd j).P (x t) k 1 :=
  charts_persist_of_abs_lt hlen hdet hx
    (fun s hs k hk ↦ abs_tiltChart_lt_of_blendAssumed hb (hass s hs) k hk)
    (fun s hs ↦ abs_tiltChart_top_lt_of_blendAssumed hb (hass s hs)) h0

end SteerCharts
end StageAux
end Skeleton
end AffineCore
