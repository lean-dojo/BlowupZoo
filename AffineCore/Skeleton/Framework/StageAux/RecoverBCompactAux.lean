/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.BoxesGeneric
import AffineCore.Skeleton.Framework.StageAux.BoxesGrowth
import AffineCore.Skeleton.Framework.StageAux.RecoverG
import AffineCore.Skeleton.Framework.StageAux.RecoverBLeaves
public import AffineCore.Skeleton.Framework.StageAux.RecoverBCompactChartsAux
public import AffineCore.Skeleton.Framework.StageAux.RecoverBCompactDriftAux
import AffineCore.Skeleton.Framework.StageAux.RecoverSCompactItems
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The compact set of the blend: geometry of the layers

Part of the compact recovery of the blend boxes of a later stage: a run that stays in the assumed
blend boxes keeps every layer in the geometric part of the compact set. Each flow map keeps
determinant `1`, each covector length stays in `[lenLo, lenHi]` because `rho` drifts by at most
`rbcDelta` from its anchor at the start of the blend (`rbc_drift_all`, `rbc_len_of_anchor_drift`),
and each vertical covector component stays above `z2Lo` because the tilts stay below their chart
bounds (`rbc_z2_all`). `rbc_geometry` collects the three.
-/

public section

noncomputable section

open Set

namespace AffineCore.Skeleton.StageAux.RecoverBCompactAux

open AffineCore.Protocol AffineCore.Protocol.StageSetup AffineCore.Skeleton.StageAux.BoxesGeneric

/-- If a covector length starts in `[lo₀, hi₀]` and `rho` drifts by at most `Δ`, with
`lenLo ≤ lo₀ e^{-Δ}` and `hi₀ e^Δ ≤ lenHi`, the length stays in `[lenLo, lenHi]`. -/
theorem rbc_len_of_anchor_drift {m : ℕ} (P : Planting m) {x : ℝ → StageState m} {a c : ℝ}
    (i : Fin m) (hz : ∀ s ∈ Icc a c, Readings.zeta P (x s) i ≠ 0)
    {lo₀ hi₀ Δ lenLo lenHi : ℝ} (hlo₀ : 0 < lo₀)
    (hanch : lo₀ ≤ ‖Readings.zeta P (x a) i‖ ∧ ‖Readings.zeta P (x a) i‖ ≤ hi₀)
    (hdrift : ∀ t ∈ Icc a c, |Readings.rho P (x t) i - Readings.rho P (x a) i| ≤ Δ)
    (hbud : lenLo ≤ lo₀ * Real.exp (-Δ) ∧ hi₀ * Real.exp Δ ≤ lenHi) (hac : a ≤ c) :
    ∀ t ∈ Icc a c, lenLo ≤ ‖Readings.zeta P (x t) i‖ ∧ ‖Readings.zeta P (x t) i‖ ≤ lenHi := by
  intro t ht
  have ha : a ∈ Icc a c := ⟨le_rfl, hac⟩
  have het : ‖Readings.zeta P (x t) i‖ = Real.exp (Readings.rho P (x t) i) :=
    RecoverG.Readings.norm_zeta_eq_exp_rho P (x t) i (hz t ht)
  have hea : ‖Readings.zeta P (x a) i‖ = Real.exp (Readings.rho P (x a) i) :=
    RecoverG.Readings.norm_zeta_eq_exp_rho P (x a) i (hz a ha)
  have hsplit : Real.exp (Readings.rho P (x t) i)
      = ‖Readings.zeta P (x a) i‖ * Real.exp (Readings.rho P (x t) i - Readings.rho P (x a) i) := by
    rw [hea, ← Real.exp_add]; congr 1; ring
  obtain ⟨hdl, hdh⟩ := abs_le.1 (hdrift t ht)
  have h0 : 0 ≤ ‖Readings.zeta P (x a) i‖ := norm_nonneg _
  rw [het, hsplit]
  constructor
  · refine hbud.1.trans ?_
    exact mul_le_mul hanch.1 (Real.exp_le_exp.2 hdl) (Real.exp_pos _).le h0
  · refine le_trans ?_ hbud.2
    exact mul_le_mul hanch.2 (Real.exp_le_exp.2 hdh) (Real.exp_pos _).le
      (hlo₀.le.trans (hanch.1.trans hanch.2))

/-- In the assumed blend boxes, `rho` of the newest layer differs from its value at the start of the
blend by at most `rhoTopDriftA`. -/
private theorem rbc_rho_drift_top_of_box {c : BlendBoxConsts} {pd : ProtocolData} {j : ℕ}
    {x : StageState (j + 1)} (h : (blendBoxes c pd j).InAssumed x) :
    |Readings.rho (setupAt pd j).P x (Fin.last j) -
        Readings.rho (setupAt pd j).P (blendStart pd j) (Fin.last j)| ≤ c.rhoTopDriftA := by
  have hb := bound_of_inAssumed_blend h (spec_rhoDriftTopB_mem c pd j)
  simp only [specRhoDriftTopB] at hb
  exact abs_le.2 ⟨hb.1, hb.2⟩

/-- The tilt `tiltIdx` of a layer is the arcsine of its horizontal unit covector. -/
private theorem rbc_tiltIdx_eq {m : ℕ} (P : Planting (m + 1)) (x : StageState (m + 1))
    (i : Fin (m + 1)) :
    tiltIdx P x i = Real.arcsin ((Readings.ehat P x i) 0) := rfl

/-- An upward covector of length at least `ℓ₀` with tilt at most `Φ ≤ π/2` has vertical component at
least `ℓ₀ cos Φ`, hence at least any `z2Lo ≤ ℓ₀ cos Φ`. -/
private theorem rbc_zeta2_floor {m : ℕ} (P : Planting (m + 1)) (x : StageState (m + 1))
    (i : Fin (m + 1)) {ℓ₀ Φ z2Lo : ℝ} (h2 : 0 < Readings.zeta P x i 1) (hℓ₀ : 0 ≤ ℓ₀)
    (hℓ : ℓ₀ ≤ ‖Readings.zeta P x i‖) (hφ : |tiltIdx P x i| ≤ Φ) (hΦ : Φ ≤ Real.pi / 2)
    (hbud : z2Lo ≤ ℓ₀ * Real.cos Φ) : z2Lo ≤ Readings.zeta P x i 1 := by
  rw [RecoverG.Readings.zeta_two_eq_norm_mul_cos P x i h2, ← rbc_tiltIdx_eq]
  exact hbud.trans (RecoverG.Growth.zeta2 hℓ hℓ₀ hφ hΦ)

/-- A state in the confining set of the growth boxes has, for each layer, determinant `1`, a flow
map norm below its cap, covector length in `[lenLoC, lenHiC]`, vertical component at least `1/8` and
amplitudes below their caps. -/
theorem rbc_anchor_of_confining {n : ℕ} {c : BoxesGrowth.Consts} {P : Planting (n + 1)}
    {F : BoxesGrowth.Frozen n} {x0 : StageState (n + 1)} (h : x0 ∈ BoxesGrowth.confining c P F)
    (i : Fin (n + 1)) :
    Mat2.det (x0.M i) = 1 ∧ ‖x0.M i‖ ≤ F.normCap i ∧
      (c.lenLoC ≤ ‖Readings.zeta P x0 i‖ ∧ ‖Readings.zeta P x0 i‖ ≤ c.lenHiC) ∧
      (1 / 8 : ℝ) ≤ Readings.zeta P x0 i 1 ∧ |x0.Theta i| ≤ F.ThetaCap i ∧
      |x0.Omega i| ≤ F.OmegaCap i := by
  obtain ⟨hdet, hnorm, hlo, hhi, hz2, hΘ, hΩ⟩ := h.2 i
  have hz : Readings.zeta P x0 i = BoxesGrowth.adjT (x0.M i) (P.p i) := by
    unfold Readings.zeta; rw [BoxesGrowth.cotrans_eq_adjT hdet]
  rw [hz]
  exact ⟨hdet, hnorm, ⟨hlo, hhi⟩, hz2.1, hΘ, hΩ⟩

/-- Along a run in the assumed blend boxes with the chart budget, covector lengths at least `ℓ i`
give vertical components at least `z2Lo` whenever `z2Lo ≤ ℓ i cos (tiltBound i)`. -/
private theorem rbc_z2_all {c : BlendBoxConsts} {pd : ProtocolData} {j : ℕ} (hj : 1 ≤ j)
    (hb : SteerCharts.BlendChartBudgetA c pd j) (hth : 0 ≤ pd.th.lenLo) (hthd : 0 ≤ pd.th.detLo)
    {a cc : ℝ} {x : ℝ → StageState (j + 1)}
    (hx : ODE.SolvesOn ((setupAt pd j).preField pd.pr pd.th) ((setupAt pd j).U pd.th) a cc x)
    (hass : ∀ t ∈ Icc a cc, (blendBoxes c pd j).InAssumed (x t))
    {cG : BoxesGrowth.Consts} {F : BoxesGrowth.Frozen j}
    (hconf : x a ∈ BoxesGrowth.confining cG (setupAt pd j).P F)
    {ℓ : Fin (j + 1) → ℝ} (hℓ0 : ∀ i, 0 ≤ ℓ i)
    (hlen : ∀ t ∈ Icc a cc, ∀ i, ℓ i ≤ ‖Readings.zeta (setupAt pd j).P (x t) i‖) {z2Lo : ℝ}
    (hbud : ∀ i, z2Lo ≤ ℓ i * Real.cos (RecoverBCompactChartsAux.rbcCTiltBound c pd j i)) :
    ∀ t ∈ Icc a cc, ∀ i : Fin (j + 1), z2Lo ≤ Readings.zeta (setupAt pd j).P (x t) i 1 := by
  have hx' := hx
  rw [RecoverBLeaves.preField_eq_fieldWith] at hx'
  have h0 : ∀ k : Fin (j + 1), 0 < Readings.zeta (setupAt pd j).P (x a) k 1 :=
    fun k ↦ (by norm_num : (0 : ℝ) < 1 / 8).trans_le (rbc_anchor_of_confining hconf k).2.2.2.1
  have hcharts := SteerCharts.charts_persist_blend_assumed hb hth hthd hx' hass h0
  have htilt := RecoverBCompactChartsAux.rbc_c_tilt_abs_of_budget hj hb hass
  intro t ht i
  exact rbc_zeta2_floor (setupAt pd j).P (x t) i (hcharts t ht i) (hℓ0 i) (hlen t ht i)
    (htilt t ht i) (RecoverBCompactChartsAux.rbc_c_tiltBound_lt_of_budget hb i).le (hbud i)

/-- Along a run in the assumed blend boxes from an anchored state, every layer keeps determinant
`1`, covector length in `[lenLo, lenHi]` and vertical component at least `z2Lo`. -/
theorem rbc_geometry {c : BlendBoxConsts} {pd : ProtocolData} {j : ℕ} (hj : 1 ≤ j)
    (hb : SteerCharts.BlendChartBudgetA c pd j) (hth : 0 ≤ pd.th.lenLo) (hthd : 0 ≤ pd.th.detLo)
    {a cc : ℝ} (hac : a ≤ cc) {x : ℝ → StageState (j + 1)}
    (hx : ODE.SolvesOn ((setupAt pd j).preField pd.pr pd.th) ((setupAt pd j).U pd.th) a cc x)
    (hass : ∀ t ∈ Icc a cc, (blendBoxes c pd j).InAssumed (x t))
    {cG : BoxesGrowth.Consts} {F : BoxesGrowth.Frozen j}
    (hconf : x a ∈ BoxesGrowth.confining cG (setupAt pd j).P F)
    {lo hi Δ : Fin (j + 1) → ℝ} (hlo : ∀ i, 0 < lo i)
    (hanch : ∀ i : Fin (j + 1), lo i ≤ ‖Readings.zeta (setupAt pd j).P (x a) i‖ ∧
      ‖Readings.zeta (setupAt pd j).P (x a) i‖ ≤ hi i)
    (hdrift : ∀ i : Fin (j + 1), ∀ t ∈ Icc a cc,
      |Readings.rho (setupAt pd j).P (x t) i - Readings.rho (setupAt pd j).P (x a) i| ≤ Δ i)
    {lenLo lenHi z2Lo : ℝ} (hlenLo : 0 ≤ lenLo)
    (hbudLen : ∀ i : Fin (j + 1), lenLo ≤ lo i * Real.exp (-Δ i) ∧ hi i * Real.exp (Δ i) ≤ lenHi)
    (hbudZ2 : ∀ i : Fin (j + 1),
      z2Lo ≤ lenLo * Real.cos (RecoverBCompactChartsAux.rbcCTiltBound c pd j i)) :
    ∀ t ∈ Icc a cc, ∀ i : Fin (j + 1), Mat2.det ((x t).M i) = 1 ∧
      (lenLo ≤ ‖Readings.zeta (setupAt pd j).P (x t) i‖ ∧
        ‖Readings.zeta (setupAt pd j).P (x t) i‖ ≤ lenHi) ∧
      z2Lo ≤ Readings.zeta (setupAt pd j).P (x t) i 1 := by
  have hlen : ∀ i : Fin (j + 1), ∀ t ∈ Icc a cc, lenLo ≤ ‖Readings.zeta (setupAt pd j).P (x t) i‖ ∧
      ‖Readings.zeta (setupAt pd j).P (x t) i‖ ≤ lenHi :=
    fun i ↦ rbc_len_of_anchor_drift (setupAt pd j).P i
      (fun s hs ↦ Along.zeta_ne_zero_of_mem_Uopen hth (hx.mem s hs) _) (hlo i) (hanch i)
      (hdrift i) (hbudLen i) hac
  have hz2 := rbc_z2_all hj hb hth hthd hx hass hconf (fun _ ↦ hlenLo)
    (fun t ht i ↦ (hlen i t ht).1) hbudZ2
  have hx' := hx
  rw [RecoverBLeaves.preField_eq_fieldWith] at hx'
  intro t ht i
  exact ⟨RecoverSCompactItems.det_eq_one_along hx' i (rbc_anchor_of_confining hconf i).1 t ht,
      hlen i t ht, hz2 t ht i⟩

/-- The drift allowance of `rho` during the blend: the drift rate bound times the blend length for
the older layers, and `rhoTopDriftA` for the newest. -/
@[expose] def rbcDelta (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ) (i : Fin (j + 1)) : ℝ :=
  if i.val < j then RecoverBCompactDriftAux.rbcDDriftBound c pd j i *
      ((setupAt pd j).inp.blendLen / (setupAt pd j).inp.Gam)
  else c.rhoTopDriftA

/-- Along a run in the assumed blend boxes, `rho` of every layer drifts from its start by at most
`rbcDelta`. -/
theorem rbc_drift_all {c : BlendBoxConsts} {pd : ProtocolData} {j : ℕ}
    (hb : SteerCharts.BlendChartBudgetA c pd j) (hth : 0 ≤ pd.th.lenLo) (hthd : 0 ≤ pd.th.detLo)
    {a cc : ℝ} {x : ℝ → StageState (j + 1)}
    (hx : ODE.SolvesOn ((setupAt pd j).preField pd.pr pd.th) ((setupAt pd j).U pd.th) a cc x)
    (hass : ∀ t ∈ Icc a cc, (blendBoxes c pd j).InAssumed (x t))
    (hx0 : x a = blendStart pd j)
    (hwin : ∀ t ∈ Icc a cc, t - a ≤ (setupAt pd j).inp.blendLen / (setupAt pd j).inp.Gam)
    {cG : BoxesGrowth.Consts} {F : BoxesGrowth.Frozen j}
    (hconf : x a ∈ BoxesGrowth.confining cG (setupAt pd j).P F)
    (hramp : ∀ t (k : Fin (j + 1)), 0 ≤ Readings.ramp pd.pr.eta (setupAt pd j).P t k ∧
      Readings.ramp pd.pr.eta (setupAt pd j).P t k ≤ 1)
    (hvhi : 0 ≤ c.carried.vthOldHiA) (hσ : ∀ l : ℕ, l + 1 < j → 0 ≤ sigAt pd l) :
    ∀ i : Fin (j + 1), ∀ t ∈ Icc a cc,
      |Readings.rho (setupAt pd j).P (x t) i - Readings.rho (setupAt pd j).P (x a) i|
        ≤ rbcDelta c pd j i := by
  have hx' := hx
  rw [RecoverBLeaves.preField_eq_fieldWith] at hx'
  have h0 : ∀ k : Fin (j + 1), 0 < Readings.zeta (setupAt pd j).P (x a) k 1 :=
    fun k ↦ (by norm_num : (0 : ℝ) < 1 / 8).trans_le (rbc_anchor_of_confining hconf k).2.2.2.1
  have hcharts := SteerCharts.charts_persist_blend_assumed hb hth hthd hx' hass h0
  have hs : ∀ l : ℕ, l < j → 0 ≤ tiltScaleAt pd l := fun l hl ↦ hb.scale_nonneg l hl.le
  intro i t ht
  unfold rbcDelta
  split_ifs with hi
  · have hd := RecoverBCompactDriftAux.rbc_d_rho_drift_blend c pd j hx hass hramp
      hb.vthOldLo_nonneg hσ hs i hi (fun s hs' k _ ↦ hcharts s hs' k) ht
    have hr : 0 ≤ RecoverBCompactDriftAux.rbcDDriftBound c pd j i :=
      RecoverBCompactDriftAux.rbc_d_rate_nonneg (BlendRates.omOldAbsB_nonneg c)
        hvhi hσ hs i hi
    exact hd.trans (mul_le_mul_of_nonneg_left (hwin t ht) hr)
  · have hlast : i = Fin.last j := Fin.ext (by
      have := i.isLt; simp only [Fin.val_last]; omega)
    subst hlast
    have h := rbc_rho_drift_top_of_box (hass t ht)
    rwa [← hx0] at h

/-- A state in the recovered growth boxes lies in the confining set and has newest covector length
in `[chiLoR, chiHiR]`. -/
theorem rbc_top_anchor_of_recovered {n : ℕ} {c : BoxesGrowth.Consts} {P : Planting (n + 1)}
    {F : BoxesGrowth.Frozen n} {y : StageState (n + 1)}
    (h : (BoxesGrowth.growthBoxes c P F).InRecovered y) :
    y ∈ BoxesGrowth.confining c P F ∧
      (c.chiLoR ≤ ‖Readings.zeta P y (Fin.last n)‖ ∧
        ‖Readings.zeta P y (Fin.last n)‖ ≤ c.chiHiR) := by
  obtain ⟨hC, -, -, -, -, hchi, -⟩ := (BoxesGrowth.inRecovered_iff c P F y).1 h
  exact ⟨hC, hchi⟩

end AffineCore.Skeleton.StageAux.RecoverBCompactAux
