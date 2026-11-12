/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Flow
import AffineCore.Skeleton.Framework.StageAux.HitsStanding
import AffineCore.Skeleton.Framework.StageAux.RecoverGTop.CoefficientRates.Windows

public import AffineCore.Skeleton.Framework.StageAux.RecoverGParent
import AffineCore.Skeleton.Framework.StageAux.RecoverSChiWGlue
public import AffineCore.Skeleton.Framework.StageAux.RecoverBCompactAux
import AffineCore.Skeleton.Framework.StageAux.BoxesGenericWF
import AffineCore.Skeleton.Framework.StageAux.BootBReadback
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverBLowerRecN7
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
import Mathlib.Topology.Sheaves.Init

/-!
# Inputs of the frame bounds from the growth and blend boxes

The frame bounds of `FramesAlongStage` need, on the growth and the blend, bounds on the vorticities
of the layers below and a window for each covector length. For leaf data in standing they follow
from the recovered growth boxes (`BG`, `zloG`, `zhiG`, `omega_feed_growth`, `zeta_feed_growth`) and
the blend boxes (`BB`, `zloB`, `zhiB`, `omega_feed_blend`, `zeta_feed_blend`), and the pre-steer run
stays in the assumed blend bands.
-/

public section

noncomputable section

open Set

namespace AffineCore.Skeleton.StageAux.FramesFeedsGB

open AffineCore.Protocol AffineCore.Protocol.StageSetup AffineCore.Leaves
open AffineCore.Skeleton.StageAux.BoxesGeneric AffineCore.Skeleton.StageAux.BoxesGrowth
open AffineCore.Skeleton.StageAux.RecoverSChiWGlue

/-- Vorticity bound for layer `k` on the growth: the largest assumed old-vorticity edge times `σ_k`
for the layers below the previous one, and the recovered previous-vorticity edge times `σ_{j-1}`. -/
@[expose] def BG (d : LeafData) (k : Fin (d.j + 1)) : ℝ :=
  if k.val + 1 < d.j then
    max |d.cG.box.OmOldLoA| |d.cG.box.OmOldHiA| * Readout.sigma d.pd k.val
  else max |d.cG.box.OmPrevLoR| |d.cG.box.OmPrevHiR| * Readout.sigma d.pd (d.j - 1)

/-- Lower covector length on the growth: `lenLoC` for the old layers and `chiLoR` for the new
one. -/
@[expose] def zloG (d : LeafData) (i : Fin (d.j + 1)) : ℝ :=
  if i.val < d.j then d.cG.box.lenLoC else d.cG.box.chiLoR

/-- Upper covector length on the growth: `lenHiC` for the old layers and `chiHiR` for the new
one. -/
@[expose] def zhiG (d : LeafData) (i : Fin (d.j + 1)) : ℝ :=
  if i.val < d.j then d.cG.box.lenHiC else d.cG.box.chiHiR

/-- If `lo σ ≤ Ω ≤ hi σ` with `σ ≥ 0`, then `|Ω| ≤ max |lo| |hi| σ`. -/
private theorem abs_le_max_mul {lo hi σ Ω : ℝ} (hσ : 0 ≤ σ) (h : lo * σ ≤ Ω ∧ Ω ≤ hi * σ) :
    |Ω| ≤ max |lo| |hi| * σ := by
  rw [abs_le]
  constructor
  · have : -(max |lo| |hi|) ≤ lo := by grind
    calc -(max |lo| |hi| * σ) = -(max |lo| |hi|) * σ := by ring
      _ ≤ lo * σ := mul_le_mul_of_nonneg_right this hσ
      _ ≤ Ω := h.1
  · exact h.2.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_max_right _ _)) hσ)

/-- If `-(lo σ) ≤ Ω ≤ hi σ` with `σ ≥ 0`, then `|Ω| ≤ max |lo| |hi| σ`. -/
private theorem abs_le_max_mul' {lo hi σ Ω : ℝ} (hσ : 0 ≤ σ) (h : -(lo * σ) ≤ Ω ∧ Ω ≤ hi * σ) :
    |Ω| ≤ max |lo| |hi| * σ := by
  rw [abs_le]
  constructor
  · have : lo ≤ max |lo| |hi| := (le_abs_self _).trans (le_max_left _ _)
    have := mul_le_mul_of_nonneg_right this hσ
    linarith [h.1]
  · exact h.2.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_max_right _ _)) hσ)

/-- For leaf data in standing with the growth boxes recovered, the vorticities below each layer
along the growth flow are bounded by `BG`. -/
theorem omega_feed_growth (d : LeafData) (hst : GenStanding d)
    (hG : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor,
      ((recordOf d).gBoxes d.pd d.j).InRecovered
        ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th t)) :
    ∀ i : Fin (d.j + 1), ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin
        ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th),
      ∀ k : Fin (d.j + 1), k.val + 1 < i.val + 1 →
        |((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th s).Omega k| ≤ BG d k := by
  have hj := hst.one_le
  have hta := ta_mem_of_standing d hst
  have hσ : ∀ n : ℕ, n + 1 ≤ d.j → 0 ≤ Readout.sigma d.pd n := fun n hn ↦ by
    have h := hst.hH.sigma_pos (n + 1) (by omega)
    have e := Bridge.readout_sigma_succ d.W d.P d.N1 d.k n
    exact le_of_lt (e ▸ h)
  intro i s hs k hki
  have hs' : s ∈ Icc (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor :=
    ⟨hs.1, hs.2.trans hta.2⟩
  have hA := RecoverGTop.gAssumed_of_gRecovered d hst (hG s hs')
  have hkj : k.val + 1 ≤ d.j := by have := i.isLt; omega
  unfold BG
  rcases Nat.lt_or_ge (k.val + 1) d.j with hlt | hge
  · rw [ite_eq_left hlt]
    have hb := RecoverGTop.assumed_of_mem d hj hA
      (BootBReadback.specOmOld_mem d.cG d.pd d.j (i := k.val) (by omega))
    have hidx : layerIdx d.j k.val = k := Fin.ext (layerIdx_val (by omega))
    simp only [specOmOld, boxOmegaOld, hidx] at hb
    rw [show (Frozen.ofStage d.cG.cap d.pd d.j).sig k = Readout.sigma d.pd k.val from rfl] at hb
    exact abs_le_max_mul (hσ k.val hkj) hb
  · rw [ite_eq_right (by omega)]
    have hk : k = BoxesGrowth.prevIdx d.j := Fin.ext (by change k.val = d.j - 1; omega)
    subst hk
    have hb := RecoverGTop.recovered_of_mem d hj (hG s hs')
      (BootBReadback.specOmPrev_mem d.cG d.pd d.j)
    simp only [specOmPrev, boxOmegaPrev] at hb
    rw [show (Frozen.ofStage d.cG.cap d.pd d.j).sig (BoxesGrowth.prevIdx d.j) =
      Readout.sigma d.pd (d.j - 1) from rfl] at hb
    exact abs_le_max_mul' (hσ (d.j - 1) (by omega)) hb

/-- For leaf data in standing with the growth boxes recovered and the length budget, each covector
length along the growth flow lies in `[zloG, zhiG]`. -/
theorem zeta_feed_growth (d : LeafData) (hst : GenStanding d) (hzb : RecoverGParent.ZetaBudget d)
    (hG : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor,
      ((recordOf d).gBoxes d.pd d.j).InRecovered
        ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th t))
    (hgsol : ODE.SolvesOn (StageField.growthField d.pd.pr (Readout.stageSetup d.pd d.j).P)
      ((Readout.stageSetup d.pd d.j).U d.pd.th) (Readout.stageSetup d.pd d.j).tin
      (Readout.stageSetup d.pd d.j).thor
      ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th)) :
    ∀ i : Fin (d.j + 1), ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin
        ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th),
      zloG d i ≤ ‖Readings.zeta (Readout.stageSetup d.pd d.j).P
          ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th s) i‖ ∧
        ‖Readings.zeta (Readout.stageSetup d.pd d.j).P
          ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th s) i‖ ≤ zhiG d i := by
  have hj := hst.one_le
  have hta := ta_mem_of_standing d hst
  have hx := hgsol.mono le_rfl hta.2
  have hx0 : (Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th
      (Readout.stageSetup d.pd d.j).tin = (Readout.stageSetup d.pd d.j).x0 := ODE.flow_self
  have hass : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin
      ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th),
      ((recordOf d).gBoxes d.pd d.j).InAssumed
        ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th t) := fun t ht ↦
    RecoverGTop.gAssumed_of_gRecovered d hst (hG t ⟨ht.1, ht.2.trans hta.2⟩)
  intro i s hs
  unfold zloG zhiG
  rcases Nat.lt_or_ge i.val d.j with hlt | hge
  · rw [ite_eq_left hlt, ite_eq_left hlt]
    have h := RecoverGParent.zeta_items_below_of d hst (RecoverGTop.chartBudgetG_of_standing d hst)
      hzb hta ⟨hx, hx0, hass⟩ i (by change i.val ≤ d.j - 1; omega) hs
    exact ⟨h.1, h.2.1⟩
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have hi : i = Fin.last d.j := Fin.ext (by rw [Fin.val_last]; have := i.isLt; omega)
    subst hi
    have hb := RecoverGTop.recovered_of_mem d hj (hG s ⟨hs.1, hs.2.trans hta.2⟩)
      (BootBReadback.specChi_mem d.cG d.pd d.j)
    simp only [specChi, boxZetaLenTop] at hb
    exact hb

/-- Vorticity bound for layer `k` on the blend: the recovered old-vorticity edges times `σ_k` and
`omPrevR σ_{j-1}` for the previous layer. -/
@[expose] def BB (d : LeafData) (k : Fin (d.j + 1)) : ℝ :=
  if k.val + 1 < d.j then
    max |d.cB.carried.omOldLoR| |d.cB.carried.omOldHiR| * Readout.sigma d.pd k.val
  else d.cB.omPrevR * Readout.sigma d.pd (d.j - 1)

/-- For leaf data in standing with the blend boxes recovered, the vorticities below each layer along
the pre-steer flow on the blend are bounded by `BB`. -/
theorem omega_feed_blend (d : LeafData) (hst : GenStanding d)
    (hB : ∀ t ∈ Icc ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th)
      ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th),
      ((recordOf d).bBoxes d.pd d.j).InRecovered
        ((Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th t)) :
    ∀ i : Fin (d.j + 1), ∀ s ∈ Icc ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th)
        ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th),
      ∀ k : Fin (d.j + 1), k.val + 1 < i.val + 1 →
        |((Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th s).Omega k| ≤ BB d k := by
  have hj := hst.one_le
  have hσ : ∀ n : ℕ, n + 1 ≤ d.j → 0 ≤ Readout.sigma d.pd n := fun n hn ↦ by
    have h := hst.hH.sigma_pos (n + 1) (by omega)
    have e := Bridge.readout_sigma_succ d.W d.P d.N1 d.k n
    exact le_of_lt (e ▸ h)
  intro i s hs k hki
  have hkj : k.val + 1 ≤ d.j := by have := i.isLt; omega
  have hR := hB s hs
  rw [Leaves.BlendTopAmplitudeLowerStatement.recordOf_bBoxes_eq_bl7 d d.pd hj] at hR
  have hR' := (Boxes.ofList_inRecovered _ _ _).1 hR
  unfold BB
  rcases Nat.lt_or_ge (k.val + 1) d.j with hlt | hge
  · rw [ite_eq_left hlt]
    have hb := hR'.2 _ (spec_OmegaOld_mem_blend d.cB d.pd d.j ⟨k.val, by omega⟩)
    simp only [spec_OmegaOld] at hb
    have hfin : (⟨(⟨k.val, (by omega : k.val < d.j - 1)⟩ : Fin (d.j - 1)).val, by omega⟩ :
        Fin (d.j + 1)) = k := Fin.ext rfl
    rw [hfin] at hb
    exact abs_le_max_mul (hσ k.val hkj) hb
  · rw [ite_eq_right (by omega)]
    have hk : k = BoxesGeneric.prevIdx d.j := Fin.ext (by change k.val = d.j - 1; omega)
    subst hk
    have hb := hR'.2 _ (spec_OmegaPrevB_mem d.cB d.pd d.j)
    simp only [specOmegaPrevB] at hb
    change |((Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th s).Omega
      (BoxesGeneric.prevIdx d.j)| ≤ d.cB.omPrevR * sigAt d.pd (d.j - 1)
    exact abs_le.2 hb

/-- Lower covector length on the blend: `zloG` shrunk by the blend drift factor. -/
@[expose] def zloB (d : LeafData) (i : Fin (d.j + 1)) : ℝ :=
  zloG d i * Real.exp (-(RecoverBCompactAux.rbcDelta d.cB d.pd d.j i))

/-- Upper covector length on the blend: `zhiG` grown by the blend drift factor. -/
@[expose] def zhiB (d : LeafData) (i : Fin (d.j + 1)) : ℝ :=
  zhiG d i * Real.exp (RecoverBCompactAux.rbcDelta d.cB d.pd d.j i)

/-- For leaf data in standing with the blend boxes recovered, each covector length along the
pre-steer flow on the blend lies in `[zloB, zhiB]`. -/
theorem zeta_feed_blend (d : LeafData) (hst : GenStanding d) (hzb : RecoverGParent.ZetaBudget d)
    (hlo : ∀ i, 0 < zloG d i)
    (hG : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor,
      ((recordOf d).gBoxes d.pd d.j).InRecovered
        ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th t))
    (hgsol : ODE.SolvesOn (StageField.growthField d.pd.pr (Readout.stageSetup d.pd d.j).P)
      ((Readout.stageSetup d.pd d.j).U d.pd.th) (Readout.stageSetup d.pd d.j).tin
      (Readout.stageSetup d.pd d.j).thor
      ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th))
    (hpre : EqOn ((Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th)
      ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th)
      (Icc (Readout.stageSetup d.pd d.j).tin ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th)))
    (hpsol : ODE.SolvesOn ((Readout.stageSetup d.pd d.j).preField d.pd.pr d.pd.th)
      ((Readout.stageSetup d.pd d.j).U d.pd.th) (Readout.stageSetup d.pd d.j).tin
      ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th)
      ((Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th))
    (hBass : ∀ t ∈ Icc ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th)
      ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th),
      (blendBoxes d.cB d.pd d.j).InAssumed
        ((Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th t)) :
    ∀ i : Fin (d.j + 1), ∀ s ∈ Icc ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th)
        ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th),
      zloB d i ≤ ‖Readings.zeta (Readout.stageSetup d.pd d.j).P
          ((Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th s) i‖ ∧
        ‖Readings.zeta (Readout.stageSetup d.pd d.j).P
          ((Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th s) i‖ ≤ zhiB d i := by
  have hj := hst.one_le
  have hth := hst.thNonneg
  have hta := ta_mem_of_standing d hst
  obtain ⟨hΓ, -, -, -, -, ht1, -⟩ := clocks_of_standing d hst
  have hat1 : (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th ≤
      (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th := by
    rw [← ht1]; have : 0 < 1 / (Readout.stageSetup d.pd d.j).inp.Gam := by positivity
    linarith
  have hx := hpsol.mono hta.1 le_rfl
  have hxa : (Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th
      ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th) =
      (Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th
        ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th) := hpre ⟨hta.1, le_rfl⟩
  have hx0 : (Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th
      ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th) = blendStart d.pd d.j := hxa
  have hconf : (Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th
      ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th) ∈
      BoxesGrowth.confining d.cG.box (setupAt d.pd d.j).P (Frozen.ofStage d.cG.cap d.pd d.j) := by
    have h := hG _ hta
    rw [HitsStanding.recordOf_gBoxes_of_one_le d d.pd hj] at h
    rw [hxa]
    exact h.1
  have hpf := steerProfileFacts_of_standing d hst
  have hramp : ∀ t (k : Fin (d.j + 1)), 0 ≤ Readings.ramp d.pd.pr.eta (setupAt d.pd d.j).P t k ∧
      Readings.ramp d.pd.pr.eta (setupAt d.pd d.j).P t k ≤ 1 := fun t k ↦
    hpf.eta_range _
  have hvhi : 0 ≤ d.cB.carried.vthOldHiA := by
    rw [hst.hcBeq]
    change 0 ≤ 2 * d.W.Cvth
    linarith [hst.hW.Cvth_gt]
  have hσ : ∀ l : ℕ, l + 1 < d.j → 0 ≤ sigAt d.pd l := fun l hl ↦ by
    have h := hst.hH.sigma_pos (l + 1) (by omega)
    have e := Bridge.readout_sigma_succ d.W d.P d.N1 d.k l
    change 0 ≤ Readout.sigma d.pd l
    exact le_of_lt (e ▸ h)
  have hwin : ∀ t ∈ Icc ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th)
      ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th),
      t - (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th ≤
        (setupAt d.pd d.j).inp.blendLen / (setupAt d.pd d.j).inp.Gam := by
    intro t ht
    have : (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th =
        (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th +
          (setupAt d.pd d.j).inp.blendLen / (setupAt d.pd d.j).inp.Gam := rfl
    linarith [ht.2]
  have hdrift :=
    RecoverBCompactAux.rbc_drift_all
        (ChartBudgetsOfStanding.blendChartBudgetA_of_standing d hst) hth.len
    hth.det hx hBass hx0 hwin hconf hramp hvhi hσ
  have hanch := zeta_feed_growth d hst hzb hG hgsol
  intro i s hs
  have hz : ∀ s ∈ Icc ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th)
      ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th),
      Readings.zeta (Readout.stageSetup d.pd d.j).P
        ((Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th s) i ≠ 0 := fun s hs ↦
    Along.zeta_ne_zero_of_mem_Uopen hth.len (hx.mem s hs) _
  have ha := hanch i _ ⟨hta.1, le_rfl⟩
  rw [← hxa] at ha
  exact RecoverBCompactAux.rbc_len_of_anchor_drift (Readout.stageSetup d.pd d.j).P i hz (hlo i)
    ha (hdrift i) ⟨le_rfl, le_rfl⟩ hat1 s hs

/-- For leaf data in standing with the blend boxes recovered on the blend, the pre-steer flow lies
in the assumed blend bands there. -/
theorem blendAssumed_along_preSteer_of_standing (d : LeafData) (hst : GenStanding d)
    (hB : ∀ t ∈ Icc ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th)
      ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th),
      ((recordOf d).bBoxes d.pd d.j).InRecovered
        ((Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th t)) :
    ∀ t ∈ Icc ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th)
      ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th),
      (blendBoxes d.cB d.pd d.j).InAssumed
        ((Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th t) := by
  have hj := hst.one_le
  intro t ht
  have hR := hB t ht
  rw [Leaves.BlendTopAmplitudeLowerStatement.recordOf_bBoxes_eq_bl7 d d.pd hj] at hR
  rw [blendBoxes_inAssumed_iff]
  rw [blendBoxes, Boxes.ofList_inRecovered] at hR
  intro b hb
  obtain ⟨hlo, hhi⟩ := BoxesGenericWF.blend_strict hst.boxFacts.strictB hst.boxFacts.scales hj b hb
  obtain ⟨h1, h2⟩ := hR.2 b hb
  exact ⟨hlo.le.trans h1, h2.trans hhi.le⟩

/-- For leaf data in standing, the clock sizes of the earlier stages are nonnegative. -/
private theorem sigma_nonneg_of_standing (d : LeafData) (hst : GenStanding d) {n : ℕ}
    (hn : n + 1 ≤ d.j) :
    0 ≤ Readout.sigma d.pd n := by
  have h := hst.hH.sigma_pos (n + 1) (by omega)
  have e := Bridge.readout_sigma_succ d.W d.P d.N1 d.k n
  exact le_of_lt (e ▸ h)

/-- `BG` is nonnegative for leaf data in standing. -/
theorem BG_nonneg (d : LeafData) (hst : GenStanding d) (k : Fin (d.j + 1)) : 0 ≤ BG d k := by
  unfold BG
  split_ifs with hk
  · exact mul_nonneg (le_max_of_le_left (abs_nonneg _))
      (sigma_nonneg_of_standing d hst hk.le)
  · exact mul_nonneg (le_max_of_le_left (abs_nonneg _))
      (sigma_nonneg_of_standing d hst (by have := hst.one_le; omega))

/-- `BB` is nonnegative for leaf data in standing. -/
theorem BB_nonneg (d : LeafData) (hst : GenStanding d) (k : Fin (d.j + 1)) : 0 ≤ BB d k := by
  unfold BB
  split_ifs with hk
  · exact mul_nonneg (le_max_of_le_left (abs_nonneg _))
      (sigma_nonneg_of_standing d hst hk.le)
  · refine mul_nonneg ?_ (sigma_nonneg_of_standing d hst (by have := hst.one_le; omega))
    rw [hst.hcBeq]
    change 0 ≤ d.L.kBlendPrev * d.epsS
    exact (mul_pos hst.hL.kBlendPrev_pos hst.hεs).le

/-- `zloG` is positive for leaf data in standing. -/
theorem zloG_pos (d : LeafData) (hst : GenStanding d) (i : Fin (d.j + 1)) : 0 < zloG d i := by
  unfold zloG
  split_ifs
  · exact hst.thNonneg.len.trans_lt hst.growthFacts.thLenLo_lt
  · exact hst.initBS.s_chiLo_pos

end AffineCore.Skeleton.StageAux.FramesFeedsGB
