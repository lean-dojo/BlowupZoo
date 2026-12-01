/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.GExpansionRec
import AffineCore.Skeleton.Framework.StageAux.RecoverGSlope
import AffineCore.Skeleton.Framework.StageAux.RecoverGTop.CoefficientRates
import AffineCore.Skeleton.Framework.StageAux.RecoverGOldRates
import AffineCore.Skeleton.Framework.StageAux.RecoverGBudgetsOfStanding

/-!
# Slope tracking along the growth run

Along a growth run the slope of the new layer must stay close to its growing-mode slope and the
slope ratio box must be recovered. `Inputs d` collects, for every run up to `c ≤ thor`, the windows
of the growth step, the derivative of `u*` with logarithmic rate `ellG` bounded by
`kLogCoef εs a u*`, and the eigen ratio window `EigenRatioAlong` of `u*` around `u*₀`.
`inputs_of_standing` proves them for leaf data in standing from the residual budgets `Residual` and
the eigen ratio row, and `band_and_box` turns them into the slope band and the recovered slope ratio
box.
-/

public section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GrowthTrackStanding

open Protocol Leaves RecoverGTop

/-- Along the run up to `c`, the slope `u*` of the new layer stays within the factor `1 ± kEigen εs`
of the planted slope `u*₀`. -/
@[expose] def EigenRatioAlong (d : LeafData) (c : ℝ) (x : ℝ → StageState (d.j + 1)) : Prop :=
  ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
    (1 - d.L.kEigen * d.epsS) * (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).ustar0 ≤
        Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) ∧
      Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) ≤
        (1 + d.L.kEigen * d.epsS) * (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).ustar0

/-- `EigenRatioAlong` for every growth run up to every `c ∈ [tin, thor]`. -/
def EigenRatioRow (d : LeafData) : Prop :=
  ∀ c ∈ Icc (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor,
    ∀ x : ℝ → StageState (d.j + 1),
    GExpansion.Along d c x → EigenRatioAlong d c x

/-- `EigenRatioAlong` from a window `1 ± Ke εs` of `(N / σ) / u*` and the window of `u*₀`. -/
private theorem eigenRatioAlong_of_ratio (d : LeafData) {c : ℝ} {x : ℝ → StageState (d.j + 1)}
    {Ke : ℝ} (hc : (Readout.stageSetup d.pd d.j).tin ≤ c)
    (hx0 : x (Readout.stageSetup d.pd d.j).tin = (Readout.stageSetup d.pd d.j).x0)
    (hKe : Ke * d.epsS < 1) (hR : 0 < NTopG d / sigJ d)
    (hdom_lo : (1 - d.L.kEigen * d.epsS) * (1 + Ke * d.epsS) ≤ 1 - Ke * d.epsS)
    (hdom_hi : 1 + Ke * d.epsS ≤ (1 + d.L.kEigen * d.epsS) * (1 - Ke * d.epsS))
    (h : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      1 - Ke * d.epsS ≤ (NTopG d / sigJ d) /
          Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) ∧
        (NTopG d / sigJ d) / Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t)
          (Fin.last d.j) ≤
          1 + Ke * d.epsS) :
    EigenRatioAlong d c x := by
  set R := NTopG d / sigJ d
  set us0 := (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).ustar0
  have hpos : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      0 < Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) := by
    intro t ht
    have h1 := (h t ht).1
    by_contra hle
    have hle' : Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) ≤
        0 := not_lt.1 hle
    have : R / Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t)
        (Fin.last d.j) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos hR.le hle'
    linarith
  have htin : (Readout.stageSetup d.pd d.j).tin ∈ Icc (Readout.stageSetup d.pd d.j).tin c :=
    ⟨le_rfl, hc⟩
  have hus0_eq : Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd d.j).P
      (Readout.stageSetup d.pd d.j).tin
      (x (Readout.stageSetup d.pd d.j).tin) (Fin.last d.j) = us0 := by rw [hx0]; rfl
  have hus0 : 0 < us0 := hus0_eq ▸ hpos _ htin
  obtain ⟨ h0lo, h0hi ⟩ := h _ htin
  rw [hus0_eq] at h0lo h0hi
  have hRlo : (1 - Ke * d.epsS) * us0 ≤ R := by rwa [le_div_iff₀ hus0] at h0lo
  have hRhi : R ≤ (1 + Ke * d.epsS) * us0 := by rwa [div_le_iff₀ hus0] at h0hi
  intro t ht
  have hut := hpos t ht
  obtain ⟨ hlo, hhi ⟩ := h t ht
  rw [le_div_iff₀ hut] at hlo
  rw [div_le_iff₀ hut] at hhi
  constructor
  · nlinarith
  · nlinarith

/-- `eigenRatioAlong_of_ratio` with a linear bound on the combined deviation. -/
private theorem eigenRatioAlong_of_ratio_lin (d : LeafData) {c : ℝ} {x : ℝ → StageState (d.j + 1)}
    {Ke : ℝ} (hc : (Readout.stageSetup d.pd d.j).tin ≤ c)
    (hx0 : x (Readout.stageSetup d.pd d.j).tin = (Readout.stageSetup d.pd d.j).x0)
    (hεs : 0 ≤ d.epsS) (hK0 : 0 ≤ Ke) (hKε : Ke * d.epsS ≤ 1 / 2) (h4K : 4 * Ke ≤ d.L.kEigen)
    (hR : 0 < NTopG d / sigJ d)
    (h : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      1 - Ke * d.epsS ≤ (NTopG d / sigJ d) /
          Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) ∧
        (NTopG d / sigJ d) / Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t)
          (Fin.last d.j) ≤
          1 + Ke * d.epsS) :
    EigenRatioAlong d c x := by
  have hkE : 0 ≤ d.L.kEigen := by linarith
  have hKε0 : 0 ≤ Ke * d.epsS := mul_nonneg hK0 hεs
  have hkEε : 0 ≤ d.L.kEigen * d.epsS := mul_nonneg hkE hεs
  refine eigenRatioAlong_of_ratio d hc hx0 (by linarith) hR ?_ ?_ h
  · nlinarith
  · nlinarith

/-- `EigenRatioRow` from the eigen ratio window of the growth-rate expansion with constant `K`, when
`4 K ≤ kEigen` and `K εs ≤ 1/2`. -/
private theorem eigenRatioRow_of_gexp (d : LeafData) (hst : GenStanding d) {K : ℝ}
    (hrow : ∀ (c : ℝ) (x : ℝ → StageState (d.j + 1)), GExpansion.Along d c x →
      GExpansion.EigenRatioAlong d c x K)
    (hK0 : 0 ≤ K) (hKε : K * d.epsS ≤ 1 / 2) (h4K : 4 * K ≤ d.L.kEigen) : EigenRatioRow d := by
  intro c hc x hAl
  have hj := hst.one_le
  have hR : 0 < NTopG d / sigJ d := by
    have hN : 0 < NTopG d := by rw [← NTopG_eq d]; exact hst.growthFacts.nlay_pos
    have hσ : 0 < sigJ d := by
      rw [← sigJ_eq d hj]; exact hst.hitsGap.sig_pos _ (by simp [BoxesGrowth.prevIdx]; omega)
    exact div_pos hN hσ
  exact eigenRatioAlong_of_ratio_lin d hc.1 hAl.2.1 hst.hεs.le hK0 hKε h4K hR (hrow c x hAl)

/-- Inputs along one growth run: the growth step windows, the derivative of `u*` with rate `ellG`,
the bound on `ellG` and the eigen ratio window. -/
structure RunInputs (d : LeafData) (c : ℝ) (x : ℝ → StageState (d.j + 1)) : Prop where
  /-- On the closed run interval, growth coefficients lie between their floors and ceilings, b
  is positive, and u* is continuous and lies in its slope window. -/
  win : GrowthWindows d c x
  /-- On the open run interval, the newest growing-mode slope u* solves (u*)′ = u* ellG. -/
  deriv : ∀ t ∈ Ioo (Readout.stageSetup d.pd d.j).tin c,
    HasDerivAt (fun s ↦ Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s
      (x s) (Fin.last d.j))
      (Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t)
        (Fin.last d.j) * ellG d x t) t
  /-- On the open run interval, |ellG| is at most kLogCoef*εs times the growth rate a*u*. -/
  ell_le : ∀ t ∈ Ioo (Readout.stageSetup d.pd d.j).tin c,
    |ellG d x t| ≤ (d.L.kLogCoef * d.epsS) *
      (Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) *
        Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j))
  /-- On the closed run interval, the newest growing-mode slope stays within 1 ± kEigen*εs of
  its planted value. -/
  eigen : EigenRatioAlong d c x

/-- `RunInputs` for every solution of the growth field from the planted state in the assumed bands,
up to every `c ∈ [tin, thor]`. -/
@[expose] def Inputs (d : LeafData) : Prop :=
  ∀ c ∈ Icc (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor,
    ∀ x : ℝ → StageState (d.j + 1),
    ODE.SolvesOn (StageField.growthField d.pd.pr (Readout.stageSetup d.pd d.j).P)
      ((Readout.stageSetup d.pd d.j).U d.pd.th)
      (Readout.stageSetup d.pd d.j).tin c x →
    x (Readout.stageSetup d.pd d.j).tin = (Readout.stageSetup d.pd d.j).x0 →
    (∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      ((recordOf d).gBoxes d.pd d.j).InAssumed (x t)) →
    RunInputs d c x

/-- Budgets for the growth tracking: the `chi` and previous gradient ratio budgets,
`64 CS CW Cvth² ≤ kGrowthDrift`, and the coefficient rates against
`kLogCoef εs sqrt (a b) / logGain`. -/
structure Residual (d : LeafData) : Prop where
  /-- The exponential newest-covector drift over the horizon fits the recovered chiLoR and
  chiHiR edges. -/
  chiB : RecoverGParent.ChiBudget d
  /-- The previous-layer landing gradient tolerance and horizon drift fit its recovered
  gradient-ratio band. -/
  aB : RecoverGParent.AratioPrevBudget d
  /-- The growth-drift letter absorbs 64 CS CW Cvth². -/
  kgd : 64 * d.W.CS * d.W.CW * d.W.Cvth ^ 2 ≤ d.L.kGrowthDrift
  /-- Half the sum of logarithmic coefficient-rate caps is at most kLogCoef*εs/logGain times
  sqrt(aLoG*bLoG). -/
  ra_rb_le : (raG d (RecoverGOldRates.alphaCapG d) + rbG d) / 2 ≤
    (d.L.kLogCoef * d.epsS / logGain d.P d.N1 d.k (d.j + 1)) * Real.sqrt (aLoG d * bLoG d)

/-- For leaf data in standing with the previous gradient ratio budget, the residual budgets hold. -/
private theorem residual_of_standing (d : LeafData) (hst : GenStanding d)
    (aB : RecoverGParent.AratioPrevBudget d) :
    Residual d := by
  have hCW : 0 < d.W.CW := by
    have h1 := hst.hW.CW_gt
    have h2 := hst.hW.vbar_gt
    linarith
  have hCv : 0 < d.W.Cvth := zero_lt_one.trans hst.hW.Cvth_gt
  have hCS : 0 < d.W.CS := zero_lt_one.trans hst.hW.CS_gt
  have hkgd : 64 * d.W.CS * d.W.CW * d.W.Cvth ^ 2 ≤ d.L.kGrowthDrift := by
    have h := hst.hDom.kGrowthDrift_dom
    have hm : 0 ≤ d.W.CS * d.W.CW * d.W.Cvth ^ 2 := by positivity
    nlinarith
  refine ⟨⟨hst.growthFacts.b1_chi_hi, hst.growthFacts.b1_chi_lo⟩,
    aB,
    hkgd, ?_⟩
  exact raG_rbG_le_of_standing d hst (growthValues_ofLetters d hst.hcGeq)

/-- For leaf data in standing, the residual budgets and the eigen ratio row give `Inputs`. -/
private theorem inputs_of_residual (d : LeafData) (hst : GenStanding d) (hR : Residual d)
    (hE : EigenRatioRow d) :
    Inputs d := by
  intro c hc x hx hx0 hA
  have hv := growthValues_ofLetters d hst.hcGeq
  have hcb := chartBudgetG_of_standing d hst
  have hchi : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      (BoxesGrowth.specChi d.cG d.pd d.j).lo' ≤ (BoxesGrowth.specChi d.cG d.pd d.j).f (x t) ∧
        (BoxesGrowth.specChi d.cG d.pd d.j).f (x t) ≤ (BoxesGrowth.specChi d.cG d.pd d.j).hi' :=
    fun t ht ↦ RecoverGParent.zetaLenTop_window_of d hst hcb hR.chiB hc ⟨hx, hx0, hA⟩ ht
  have hAprev : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      (BoxesGrowth.specAPrev d.cG d.pd d.j).lo' ≤ (BoxesGrowth.specAPrev d.cG d.pd d.j).f (x t) ∧
        (BoxesGrowth.specAPrev d.cG d.pd d.j).f (x t) ≤ (BoxesGrowth.specAPrev d.cG d.pd d.j).hi' :=
    fun t ht ↦ RecoverGParent.ampRatioPrev_window_of d hst hR.aB ⟨hx, hx0, hA⟩ ht
  obtain ⟨ hF, hwin ⟩ := growthWindows_of_assumed d hst hv hc ⟨hx, hx0, hA⟩ hchi hAprev
  set μ' : ℝ := d.L.kLogCoef * d.epsS / logGain d.P d.N1 d.k (d.j + 1)
  have hμ0 : 0 < d.L.kLogCoef * d.epsS := hst.hitsGap.mu_pos
  have hL : 1 ≤ logGain d.P d.N1 d.k (d.j + 1) := by
    obtain ⟨ -, -, -, -, hS5, - ⟩ := hst.hschedF (d.j + 1) (clockLaw_of d hst hst.hCdef)
    have h1 : 1 ≤ d.epsS * logGain d.P d.N1 d.k (d.j + 1) := (hS5.1 (d.j + 1) (by omega) le_rfl).2.1
    have h2 : d.epsS ≤ 1 / 2 := hst.hsmall.epss_le_half
    have h3 : 0 < logGain d.P d.N1 d.k (d.j + 1) := hst.sched.logGain_pos
    nlinarith
  have hμ'0 : 0 ≤ μ' := div_nonneg hμ0.le (by linarith)
  have hμ'le : μ' ≤ d.L.kLogCoef * d.epsS := div_le_self hμ0.le hL
  refine ⟨hwin, ustar_deriv_of_facts d hst hv ⟨hx, hx0, hA⟩ hF, ?_, hE c hc x ⟨hx, hx0, hA, hF⟩⟩
  intro t ht
  have hrates := RecoverGOldRates.oldLayerRates_of d hst hcb ⟨hx, hx0, hA⟩ t ht
  have h := ell_le_mu_of_facts d hst hv ⟨hx, hx0, hA⟩ hF hμ'0 hR.ra_rb_le ht hrates
  refine h.trans (mul_le_mul_of_nonneg_right hμ'le (mul_nonneg ?_ ?_))
  · exact (aLoG_pos d hst hst.hCdef).le.trans (hwin.acoef_lo t (Ioo_subset_Icc_self ht))
  · exact Real.sqrt_nonneg _

/-- The constant `10 kGrowthDrift + 4 (kEpsA + kGrowthDrift + 2 K_og)` of the eigen ratio row. -/
def Krow (d : LeafData) : ℝ :=
  10 * d.L.kGrowthDrift + 4 * (d.L.kEpsA + d.L.kGrowthDrift + 2 * GExpansion.K_og d.W)

/-- `Krow` is nonnegative for leaf data in standing. -/
private theorem Krow_nonneg (d : LeafData) (hst : GenStanding d) : 0 ≤ Krow d := by
  unfold Krow GExpansion.K_og
  have h1 := hst.hL.kGrowthDrift_pos
  have h2 := hst.hL.kEpsA_pos
  have h3 : 0 < d.W.Cvth := zero_lt_one.trans hst.hW.Cvth_gt
  positivity

/-- For leaf data in standing with the eigen row of the expansion and `4 Krow ≤ kEigen`, `Inputs`
holds. -/
theorem inputs_of_standing (d : LeafData) (hst : GenStanding d) (hrow : GexpEigenRec)
    (h4K : 4 * Krow d ≤ d.L.kEigen) : Inputs d :=
  have hKε : Krow d * d.epsS ≤ 1 / 2 := by
    have h1 : d.L.kEigen * d.epsS ≤ d.eps := hst.hsmall.eigen_eps
    have h2 : d.eps ≤ min (min (1 / 4) d.P.sStar) d.W.Ctl := hst.hεle
    have h3 : min (min (1 / 4 : ℝ) d.P.sStar) d.W.Ctl ≤ 1 / 4 :=
      (min_le_left _ _).trans (min_le_left _ _)
    have h4 : 0 ≤ d.epsS := hst.hεs.le
    nlinarith [Krow_nonneg d hst]
  inputs_of_residual d hst (residual_of_standing d hst
        (RecoverGBudgetsOfStanding.aratioPrevBudget_of_standing d hst))
    (eigenRatioRow_of_gexp d hst (fun c x hAl ↦ hrow d c x hst hAl (Krow d) le_rfl hKε)
      (Krow_nonneg d hst) hKε h4K)

/-- Under the domination of `kEigen` by the other letters, `4 Krow ≤ kEigen`. -/
theorem four_Krow_le (d : LeafData) (hst : GenStanding d)
    (hdom : 16 * d.L.kEpsA + 48 * d.L.kRhoIncr + 64 * d.L.kGrowthDrift +
      256 * d.W.Cvth + 40 ≤ d.L.kEigen) :
    4 * Krow d ≤ d.L.kEigen := by
  unfold Krow GExpansion.K_og
  have h1 := hst.hL.kGrowthDrift_pos
  have h2 := hst.hL.kRhoIncr_pos
  linarith

/-- For leaf data in standing with `Inputs`, along every growth run the slope stays in its band and
the slope ratio lies in `[rLoR, rHiR]`. -/
theorem band_and_box (d : LeafData) (hst : GenStanding d) (hIn : Inputs d)
    {c : ℝ} (hc : c ∈ Icc (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor)
    {x : ℝ → StageState (d.j + 1)} (hrun : GenGrowthRun d c x) :
    (∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      (1 - d.L.kLogCoef * d.epsS) * Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t
        (x t) (Fin.last d.j) ≤
          Readings.slope (x t) (Fin.last d.j) ∧
        Readings.slope (x t) (Fin.last d.j) ≤
          (1 + d.L.kLogCoef * d.epsS) * Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t
            (x t) (Fin.last d.j)) ∧
    (∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      d.cG.box.rLoR ≤ SlopeRatio.slopeRatio (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).ustar0
          (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).seedAmp (Fin.last d.j) (x t) ∧
        SlopeRatio.slopeRatio (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).ustar0
          (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).seedAmp (Fin.last d.j) (x t) ≤
            d.cG.box.rHiR) := by
  have ⟨hx, hx0, hA⟩ := hrun
  cases d with
  | mk W L P eps epsS dev N1 k C cG cB cS K k1 j =>
    have hHg := hst.hitsGap
    have hG := hst.growthFacts
    have hj : 1 ≤ j := hst.one_le
    obtain ⟨ n, rfl ⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    dsimp only [Leaves.LeafData.pd] at hc hx hx0 hA ⊢
    set pd := Protocol.protocolData W.CS P N1 k
    set Sset := Readout.stageSetup pd (n + 1)
    have hidx := (hst.idx (n + 1) (Nat.lt_succ_self _)).2
    have hPF := InitGeneric.planting_facts_of_hypH hst.hH hidx
    obtain ⟨ hwin, hder, hell, heig ⟩ := hIn c hc x hx hx0 hA
    set F := BoxesGrowth.Frozen.ofStage cG.cap pd (n + 1) with hF
    set μ : ℝ := L.kLogCoef * epsS
    set δ : ℝ := L.kEigen * epsS
    have hΘx0 : Sset.x0.Theta (Fin.last (n + 1)) = Sset.inp.seed := hPF.top_Theta
    have hΩx0 : Sset.x0.Omega (Fin.last (n + 1)) = F.ustar0 * Sset.inp.seed := hPF.top_Omega
    have hseed : Sset.inp.seed < 0 := hG.seed_neg
    have hS0 : F.seedAmp = -Sset.inp.seed := by
      change Readings.Pamp Sset.x0 (Fin.last (n + 1)) = _
      unfold Readings.Pamp; rw [hΘx0]
    have hΘa : (x Sset.tin).Theta (Fin.last (n + 1)) = -F.seedAmp := by rw [hx0, hS0, neg_neg, hΘx0]
    have hua : Readings.slope (x Sset.tin) (Fin.last (n + 1)) = F.ustar0 := by
      rw [hx0]; unfold Readings.slope; rw [hΩx0, hΘx0]; field_simp [hseed.ne]
    have husa : Readings.ustar pd.pr.eta Sset.P Sset.tin (x Sset.tin) (Fin.last (n + 1)) =
        F.ustar0 := by
      rw [hx0, hF]
      rfl
    have hμ0 : 0 < μ := hHg.mu_pos
    have hμ1 : μ < 1 := hHg.mu_lt_one
    have hδ1 : δ < 1 := by
      have h1 : L.kEigen * epsS ≤ eps := hst.hsmall.eigen_eps
      have h2 : eps ≤ min (min (1 / 4) P.sStar) W.Ctl := hst.hεle
      have h3 : min (min (1 / 4 : ℝ) P.sStar) W.Ctl ≤ 1 / 4 :=
        (min_le_left _ _).trans (min_le_left _ _)
      change L.kEigen * epsS < 1
      linarith
    have hus0 : 0 < F.ustar0 := hHg.ustar0_pos
    have hS0pos : 0 < F.seedAmp := by rw [hS0]; linarith
    have husLo0 : 0 < (1 - δ) * F.ustar0 := mul_pos (by linarith) hus0
    have haLo := aLoG_pos _ hst hst.hCdef
    have Gb : HitsGrowth.SlopeReadings pd.pr.eta Sset.P x (Fin.last (n + 1)) Sset.tin c μ
        (aLoG ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, n + 1⟩)
        (aHiG ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, n + 1⟩)
        ((1 - δ) * F.ustar0) ((1 + δ) * F.ustar0)
          (ellG ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, n + 1⟩ x) :=
      { acoef_lo := fun t ht ↦ hwin.acoef_lo t (Ioo_subset_Icc_self ht)
        acoef_hi := fun t ht ↦ hwin.acoef_hi t (Ioo_subset_Icc_self ht)
        ustar_cont := hwin.ustar_cont
        ustar_lo := fun t ht ↦ (heig t ht).1
        ustar_hi := fun t ht ↦ (heig t ht).2
        ustar_deriv := hder
        ell_le := hell }
    have hb : ∀ t ∈ Ioo Sset.tin c, 0 ≤ Readings.bcoef Sset.P (x t) (Fin.last (n + 1)) :=
      fun t ht ↦ (hwin.bcoef_pos t (Ioo_subset_Icc_self ht)).le
    have hlo : cG.box.rLoR ≤ (1 - μ) * (1 - δ) := hHg.ratio_lo_le
    have hhi : (1 + μ) * (1 + δ) ≤ cG.box.rHiR := hHg.ratio_hi_ge
    exact ⟨RecoverGSlope.slope_band_of_stepG hx (Fin.last (n + 1)) hμ0 hμ1 husLo0 hus0 hS0pos Gb
        haLo hb hΘa hua husa,
      RecoverGSlope.slopeRatio_box_of_stepG hx (Fin.last (n + 1)) hμ0 hμ1 hδ1 hus0 hS0pos Gb haLo hb
        hΘa hua husa hlo hhi⟩

end GrowthTrackStanding
end StageAux
end Skeleton
end AffineCore
