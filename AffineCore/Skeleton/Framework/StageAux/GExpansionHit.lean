/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Leaves.R05
import AffineCore.Skeleton.Framework.StageAux.GExpansionDrift
import AffineCore.Skeleton.Framework.StageAux.HitsSigns
import AffineCore.Skeleton.Framework.PlantFacts
import AffineCore.Skeleton.Framework.PlantBridge
import AffineCore.Skeleton.Construction.StageAnalysis.TauWindow
import AffineCore.Skeleton.Framework.StageAnalysis.SchedFacets
public import AffineCore.Skeleton.Framework.StageAux.GExpansionRates
import AffineCore.Skeleton.Framework.StageAux.GenUpToWramp
import AffineCore.Skeleton.Framework.StageAux.GrowthPlantingOfHypH.PlantedState
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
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
# The hit time of the growth phase

Along a growth run, `log Pamp` of the new layer grows at the rate `a · slope`
(`gd2a_log_Pamp_hasDerivAt`), it starts at the seed `N^{-(k + 6)}` and the target is `N^{β - 1}`, so
the gap to cover is the log gain `logGain` (`gd2a_log_gap`). With the rate within `1 ± Kg εs` of `Γ`
this gives the hit-time claim `HitTauClaim`: the growth phase lasts about `logGain / Γ`, and the
whole stage fits in `(1 + Klen εs) / σ''` (`hitTau_along`, `hitTau_along_of_standing`,
`hitTau_of_gamma`). The `gd2s_*` lemmas read the schedule facts used on the way.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GExpansionHit

open Protocol Protocol.StageSetup Leaves StageAnalysis RecoverGTop

/-- Along a solution of the growth field, the amplitude of the new layer is continuous. -/
private theorem gd2a_Pamp_continuousOn {d : LeafData} {c : ℝ} {x : ℝ → StageState (d.j + 1)}
    (hsol : ODE.SolvesOn (StageField.growthField d.pd.pr (Readout.stageSetup d.pd d.j).P)
      ((Readout.stageSetup d.pd d.j).U d.pd.th) (Readout.stageSetup d.pd d.j).tin c x) :
    ContinuousOn (fun s ↦ Readings.Pamp (x s) (Fin.last d.j))
      (Icc (Readout.stageSetup d.pd d.j).tin c) :=
  continuousOn_Pamp_of_solvesOn hsol _

/-- Along a solution of the growth field with `Pamp > 0`, `log Pamp` of the new layer has derivative
`acoef · slope`. -/
private theorem gd2a_log_Pamp_hasDerivAt {d : LeafData} {c : ℝ} {x : ℝ → StageState (d.j + 1)}
    (hsol : ODE.SolvesOn (StageField.growthField d.pd.pr (Readout.stageSetup d.pd d.j).P)
      ((Readout.stageSetup d.pd d.j).U d.pd.th) (Readout.stageSetup d.pd d.j).tin c x)
    {t : ℝ} (ht : t ∈ Ioo (Readout.stageSetup d.pd d.j).tin c)
    (hpos : 0 < Readings.Pamp (x t) (Fin.last d.j)) :
    HasDerivAt (fun s ↦ Real.log (Readings.Pamp (x s) (Fin.last d.j)))
      (Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) *
        Readings.slope (x t) (Fin.last d.j)) t :=
  hasDerivAt_log_Pamp_of_solvesOn hsol _ ht hpos

/-- For leaf data in standing, the planted amplitude is `N^{-(k + seedSlack)}`. -/
private theorem gd2a_Pamp_tin (d : LeafData) (hst : GenStanding d) {x : ℝ → StageState (d.j + 1)}
    (hx0 : x (Readout.stageSetup d.pd d.j).tin = (Readout.stageSetup d.pd d.j).x0) :
    Readings.Pamp (x (Readout.stageSetup d.pd d.j).tin) (Fin.last d.j) =
      N d.P d.N1 (d.j + 1) ^ (-((d.k (d.j + 1) : ℝ) + seedSlack)) := by
  obtain ⟨j', e⟩ : ∃ j', d.j = j' + 1 := ⟨d.j - 1, by have := hst.one_le; omega⟩
  rw [hx0]
  unfold Readings.Pamp
  have h : ((Readout.stageSetup d.pd d.j).x0).Theta (Fin.last d.j) =
      thetaSeed d.P d.N1 d.k (d.j + 1) := by
    rw [← GenUpToWramp.inp_seed_eq d.W d.P d.N1 d.k d.j]
    change ((Readout.stageSetup d.pd d.j).x0).Theta (Fin.last d.j) =
      (Readout.stageSetup d.pd d.j).inp.seed
    rw [e, stageSetup_succ_x0, Theta_plantState_last]
  rw [h]
  unfold thetaSeed
  rw [neg_neg]

/-- For leaf data in standing, the planted amplitude is positive and `log (target / Pamp(tin))` is
the log gain of the stage. -/
private theorem gd2a_log_gap (d : LeafData) (hst : GenStanding d) {x : ℝ → StageState (d.j + 1)}
    (hx0 : x (Readout.stageSetup d.pd d.j).tin = (Readout.stageSetup d.pd d.j).x0) :
    0 < Readings.Pamp (x (Readout.stageSetup d.pd d.j).tin) (Fin.last d.j) ∧
      Real.log ((Readout.stageSetup d.pd d.j).inp.target /
        Readings.Pamp (x (Readout.stageSetup d.pd d.j).tin) (Fin.last d.j)) =
        logGain d.P d.N1 d.k (d.j + 1) := by
  have hN : 0 < N d.P d.N1 (d.j + 1) :=
    lt_trans zero_lt_one (GrowthPlanting.one_lt_N_of_pre (GrowthPlanting.PreStanding.of hst) _
      (by omega))
  refine ⟨by rw [gd2a_Pamp_tin d hst hx0]; exact Real.rpow_pos_of_pos hN _, ?_⟩
  have h := GrowthPlanting.log_target_div_seed (GrowthPlanting.PreStanding.of hst)
  have es : -(Readout.stageSetup d.pd d.j).inp.seed =
      Readings.Pamp (x (Readout.stageSetup d.pd d.j).tin) (Fin.last d.j) := by
    change -(Readout.inputs d.pd d.j).seed = _
    rw [GrowthPlanting.inputs_seed_eq d, gd2a_Pamp_tin d hst hx0]
    unfold thetaSeed
    rw [neg_neg]
  rw [es] at h
  exact h

/-- The target amplitude of stage `j` is `N^{β - 1}`. -/
private theorem gd2a_target_eq (d : LeafData) :
    (Readout.stageSetup d.pd d.j).inp.target = N d.P d.N1 (d.j + 1) ^ (beta - 1) :=
  GrowthPlanting.inputs_target_eq d

/-- For leaf data in standing, the schedule facts `SchedS5` and `SchedS9` at stage `j + 1`. -/
private theorem gd2s_S5_S9 (d : LeafData) (hst : GenStanding d) :
    SchedS5 d.W d.P d.epsS d.N1 d.k (d.j + 1) ∧
      SchedS9 d.P d.epsS d.N1 d.k d.S.sigma (tiltAlong d.P d.N1 d.k d.S.sigma)
        (rateAlong d.P d.N1 d.k d.S.sigma) (steerRateAlong d.P d.N1 d.k)
        (tiltAmpAlong d.P d.N1 d.k d.S.sigma) (d.j + 1) := by
  have hc := RecoverGTop.clockLaw_of d hst hst.hCdef
  exact ⟨hst.hschedF.S5 hc, hst.hschedF.S9 hc⟩

/-- For leaf data in standing, the log gain `LTopG` of the stage is at least `4`. -/
theorem gd2s_four_le_L (d : LeafData) (hst : GenStanding d) : 4 ≤ RecoverGTop.LTopG d := by
  have hj := hst.one_le
  obtain ⟨hS5, -⟩ := gd2s_S5_S9 d hst
  have hL1 := hS5.one_le_eps_L (l := d.j + 1) (by omega) le_rfl
  obtain ⟨-, -, hεs4⟩ := RecoverGTop.sAngG_window d hst
  have hεs := hst.hεs
  unfold RecoverGTop.LTopG
  nlinarith only [hL1, hεs4, hεs]

/-- For leaf data in standing, the log gain `LTopG` is at least `2`. -/
private theorem gd2s_two_le_L (d : LeafData) (hst : GenStanding d) : 2 ≤ RecoverGTop.LTopG d :=
  le_trans (by norm_num) (gd2s_four_le_L d hst)

/-- For leaf data in standing, `1 / LTopG ≤ εs`. -/
theorem gd2s_L_inv_le_epss (d : LeafData) (hst : GenStanding d) :
    (RecoverGTop.LTopG d)⁻¹ ≤ d.epsS := by
  have hj := hst.one_le
  obtain ⟨hS5, -⟩ := gd2s_S5_S9 d hst
  have hL1 := hS5.one_le_eps_L (l := d.j + 1) (by omega) le_rfl
  have hL0 := hS5.L_pos (l := d.j + 1) (by omega) le_rfl
  unfold RecoverGTop.LTopG
  rw [inv_le_iff_one_le_mul₀ hL0]
  linarith [hL1]

/-- For leaf data in standing, `εs ≤ 1/2`. -/
private theorem gd2s_epss_le_half (d : LeafData) (hst : GenStanding d) : d.epsS ≤ 1 / 2 :=
  hst.hsmall.epss_le_half

/-- `GamTopG d` is the readout rate `Γ` of stage `j + 1`. -/
private theorem gd2s_Gam_eq (d : LeafData) :
    RecoverGTop.GamTopG d = d.S.Gam d.P d.N1 d.k (d.j + 1) := rfl

/-- For leaf data in standing, the rate `GamTopG` is positive. -/
private theorem gd2s_Gam_pos (d : LeafData) (hst : GenStanding d) : 0 < RecoverGTop.GamTopG d := by
  rw [gd2s_Gam_eq]
  exact hst.sched.Gam_pos

/-- For leaf data in standing, `Γ ≥ (1 - εs) LTopG σ_{j-1}`. -/
private theorem gd2s_rate_window (d : LeafData) (hst : GenStanding d) :
    (1 - d.epsS) * (RecoverGTop.LTopG d * d.S.sigma (d.j - 1)) ≤ RecoverGTop.GamTopG d := by
  have hj := hst.one_le
  obtain ⟨-, hS9⟩ := gd2s_S5_S9 d hst
  have h := hS9.Gam_ge (j := d.j + 1) (by omega) le_rfl
  rw [show d.j + 1 - 2 = d.j - 1 by omega] at h
  exact h

/-- Along a growth run whose rate `a · slope` stays within `1 ± Kg εs` of `Γ`, the hit-time claim
holds for the hit time of the target. -/
private theorem hitTau_along (d : LeafData) (hst : GenStanding d) {x : ℝ → StageState (d.j + 1)}
    {Kg : ℝ} (hsol : ODE.SolvesOn (StageField.growthField d.pd.pr (Readout.stageSetup d.pd d.j).P)
      ((Readout.stageSetup d.pd d.j).U d.pd.th) (Readout.stageSetup d.pd d.j).tin
      (Readout.stageSetup d.pd d.j).thor x)
    (hx0 : x (Readout.stageSetup d.pd d.j).tin = (Readout.stageSetup d.pd d.j).x0)
    (hpos : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor,
      0 < Readings.Pamp (x t) (Fin.last d.j))
    (hAU : ∀ t ∈ Ioo (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor,
      (1 - Kg * d.epsS) * GamTopG d ≤
          Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) *
            Readings.slope (x t) (Fin.last d.j) ∧
        Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) *
            Readings.slope (x t) (Fin.last d.j) ≤ (1 + Kg * d.epsS) * GamTopG d)
    (hKg : 0 ≤ Kg) (hs1 : 6 * Kg * d.epsS ≤ 1) (hs2 : (4 * Kg + 8) * d.epsS ≤ 1)
    (hL2 : 2 ≤ LTopG d) (hLinv : (LTopG d)⁻¹ ≤ d.epsS) (he : d.epsS ≤ 1 / 2) (hΓ : 0 < GamTopG d)
    (hΓL : (1 - d.epsS) * (LTopG d * (Protocol.readout d.W d.P d.N1 d.k).sigma (d.j - 1)) ≤
      GamTopG d)
    (hCS : (1 + 2 * (Kg * d.epsS)) * (1 + 2 * d.epsS) ≤ d.W.CS) :
    (Readout.stageSetup d.pd d.j).inp.target ≤
        Readings.Pamp (x (Readout.stageSetup d.pd d.j).thor) (Fin.last d.j) ∧
      ODE.hitTime (fun s ↦ Readings.Pamp (x s) (Fin.last d.j))
          (Readout.stageSetup d.pd d.j).inp.target
          (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor ∈
        Ioc (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor ∧
      Readings.Pamp (x (ODE.hitTime (fun s ↦ Readings.Pamp (x s) (Fin.last d.j))
          (Readout.stageSetup d.pd d.j).inp.target (Readout.stageSetup d.pd d.j).tin
          (Readout.stageSetup d.pd d.j).thor)) (Fin.last d.j) =
        (Readout.stageSetup d.pd d.j).inp.target ∧
      StrictMonoOn (fun s ↦ Readings.Pamp (x s) (Fin.last d.j))
        (Icc (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor) ∧
      ∀ t ∈ Ioo (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor,
        GExpansion.HitTauClaim Kg (4 * Kg + 8) d.epsS (GamTopG d) (LTopG d)
          ((Protocol.readout d.W d.P d.N1 d.k).sigma (d.j - 1))
          (Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) *
            Readings.slope (x t) (Fin.last d.j))
          (ODE.hitTime (fun s ↦ Readings.Pamp (x s) (Fin.last d.j))
              (Readout.stageSetup d.pd d.j).inp.target (Readout.stageSetup d.pd d.j).tin
              (Readout.stageSetup d.pd d.j).thor - (Readout.stageSetup d.pd d.j).tin) := by
  have hj : 1 ≤ d.j := hst.one_le
  have hεs : 0 ≤ d.epsS := hst.hεs.le
  have hσ : 0 < (Protocol.readout d.W d.P d.N1 d.k).sigma (d.j - 1) := hst.hH.sigma_pos _ (by omega)
  have hx : Kg * d.epsS ≤ 1 / 2 := by nlinarith
  have hL0 : 0 < LTopG d := by linarith
  have hthor : (Readout.stageSetup d.pd d.j).thor =
      (Readout.stageSetup d.pd d.j).tin +
        d.W.CS / (Protocol.readout d.W d.P d.N1 d.k).sigma (d.j - 1) := by
    have h : (Readout.stageSetup d.pd d.j).thor - (Readout.stageSetup d.pd d.j).tin =
        d.W.CS / (Protocol.readout d.W d.P d.N1 d.k).sigma (d.j - 1) :=
      RecoverGTop.horizon_eq d.W d.P d.N1 d.k hj
    linarith
  obtain ⟨_, hgap⟩ := gd2a_log_gap d hst hx0
  have htarget : 0 < (Readout.stageSetup d.pd d.j).inp.target := by
    rw [gd2a_target_eq]
    exact Real.rpow_pos_of_pos (lt_trans zero_lt_one
      (GrowthPlanting.one_lt_N_of_pre (GrowthPlanting.PreStanding.of hst) _ (by omega))) _
  have hfit : (Readout.stageSetup d.pd d.j).tin + LTopG d / ((1 - Kg * d.epsS) * GamTopG d) ≤
      (Readout.stageSetup d.pd d.j).thor := by
    rw [hthor]
    linarith [GExpansionDrift.gd_fit hL0 hΓ hσ (by positivity) hx hεs he hΓL hCS]
  have hrate : ∀ t ∈ Ioo (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor,
      ∃ r, HasDerivAt (fun s ↦ Real.log (Readings.Pamp (x s) (Fin.last d.j))) r t ∧
        (1 - Kg * d.epsS) * GamTopG d ≤ r ∧ r ≤ (1 + Kg * d.epsS) * GamTopG d :=
    fun t ht ↦ ⟨_, gd2a_log_Pamp_hasDerivAt hsol ht (hpos t (Ioo_subset_Icc_self ht)), hAU t ht⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := TauWindow.gexp_hitTau_of_rate
    (fun s ↦ Readings.Pamp (x s) (Fin.last d.j)) (Readout.stageSetup d.pd d.j).tin
    (Readout.stageSetup d.pd d.j).thor (Readout.stageSetup d.pd d.j).inp.target (GamTopG d) Kg
    d.epsS
    (LTopG d) hΓ (by positivity) hx htarget (gd2a_Pamp_continuousOn hsol) hpos hrate hgap hL2 hfit
  refine ⟨h1, h2, h3, h6, fun t ht ↦ ⟨hAU t ht, h4, h5, ?_⟩⟩
  exact GExpansionDrift.gd_stage_len_Klen hL2 hΓ hσ hεs he hKg hLinv hs1 hs2 hΓL
    (by linarith [h4.2])

/-- `hitTau_along` for leaf data in standing. -/
private theorem hitTau_along_of_standing (d : LeafData) (hst : GenStanding d)
    {x : ℝ → StageState (d.j + 1)} {Kg : ℝ}
    (hsol : ODE.SolvesOn (StageField.growthField d.pd.pr (Readout.stageSetup d.pd d.j).P)
      ((Readout.stageSetup d.pd d.j).U d.pd.th) (Readout.stageSetup d.pd d.j).tin
      (Readout.stageSetup d.pd d.j).thor x)
    (hx0 : x (Readout.stageSetup d.pd d.j).tin = (Readout.stageSetup d.pd d.j).x0)
    (hpos : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor,
      0 < Readings.Pamp (x t) (Fin.last d.j))
    (hAU : ∀ t ∈ Ioo (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor,
      (1 - Kg * d.epsS) * GamTopG d ≤
          Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) *
            Readings.slope (x t) (Fin.last d.j) ∧
        Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) *
            Readings.slope (x t) (Fin.last d.j) ≤ (1 + Kg * d.epsS) * GamTopG d)
    (hKg : 0 ≤ Kg) (hs1 : 6 * Kg * d.epsS ≤ 1) (hs2 : (4 * Kg + 8) * d.epsS ≤ 1)
    (hCS : (1 + 2 * (Kg * d.epsS)) * (1 + 2 * d.epsS) ≤ d.W.CS) :
    ∀ t ∈ Ioo (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor,
      GExpansion.HitTauClaim Kg (4 * Kg + 8) d.epsS (GamTopG d) (LTopG d)
        ((Protocol.readout d.W d.P d.N1 d.k).sigma (d.j - 1))
        (Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) *
          Readings.slope (x t) (Fin.last d.j))
        (ODE.hitTime (fun s ↦ Readings.Pamp (x s) (Fin.last d.j))
            (Readout.stageSetup d.pd d.j).inp.target (Readout.stageSetup d.pd d.j).tin
            (Readout.stageSetup d.pd d.j).thor - (Readout.stageSetup d.pd d.j).tin) :=
  (hitTau_along d hst hsol hx0 hpos hAU hKg hs1 hs2 (gd2s_two_le_L d hst) (gd2s_L_inv_le_epss d hst)
    (gd2s_epss_le_half d hst) (gd2s_Gam_pos d hst) (gd2s_rate_window d hst) hCS).2.2.2.2

/-- The hit-time claim along a growth run up to `thor`, from the rate window of `a · slope`. -/
theorem hitTau_of_gamma (d : LeafData) (hst : GenStanding d) {x : ℝ → StageState (d.j + 1)}
    (hA : GExpansion.Along d (Readout.stageSetup d.pd d.j).thor x)
    {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hμ : (raG d (RecoverGOldRates.alphaCapG d) + rbG d) / 2 ≤ μ * Real.sqrt (aLoG d * bLoG d))
    {Kgam ν Kg : ℝ} (hγ : GExpansion.GammaWindowAlong d (Readout.stageSetup d.pd d.j).thor x Kgam)
    (hKgam : 0 ≤ Kgam) (hν : μ ≤ ν * d.epsS) (hg1 : Kgam * d.epsS ≤ 1) (hν1 : ν * d.epsS ≤ 1)
    {C : ℝ} (hC : Kgam * d.epsS * (ν * d.epsS) ≤ C * d.epsS) (hKgKgam : Kgam + ν + C ≤ Kg)
    (hKg : 0 ≤ Kg) (hs1 : 6 * Kg * d.epsS ≤ 1) (hs2 : (4 * Kg + 8) * d.epsS ≤ 1)
    (hCS : (1 + 2 * (Kg * d.epsS)) * (1 + 2 * d.epsS) ≤ d.W.CS) :
    ∀ t ∈ Ioo (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor,
      GExpansion.HitTauClaim Kg (4 * Kg + 8) d.epsS (GamTopG d) (LTopG d)
        ((Protocol.readout d.W d.P d.N1 d.k).sigma (d.j - 1))
        (Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) *
          Readings.slope (x t) (Fin.last d.j))
        (ODE.hitTime (fun s ↦ Readings.Pamp (x s) (Fin.last d.j))
            (Readout.stageSetup d.pd d.j).inp.target (Readout.stageSetup d.pd d.j).tin
            (Readout.stageSetup d.pd d.j).thor - (Readout.stageSetup d.pd d.j).tin) := by
  have hj : 1 ≤ d.j := hst.one_le
  have hσ : 0 < (Protocol.readout d.W d.P d.N1 d.k).sigma (d.j - 1) := hst.hH.sigma_pos _ (by omega)
  have hc : (Readout.stageSetup d.pd d.j).tin ≤ (Readout.stageSetup d.pd d.j).thor := by
    have h : (Readout.stageSetup d.pd d.j).thor - (Readout.stageSetup d.pd d.j).tin =
        d.W.CS / (Protocol.readout d.W d.P d.N1 d.k).sigma (d.j - 1) :=
      RecoverGTop.horizon_eq d.W d.P d.N1 d.k hj
    have : 0 ≤ d.W.CS / (Protocol.readout d.W d.P d.N1 d.k).sigma (d.j - 1) :=
      div_nonneg (zero_lt_one.trans hst.hW.CS_gt).le hσ.le
    linarith
  have hpos : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor,
      0 < Readings.Pamp (x t) (Fin.last d.j) := fun t ht ↦ by
    have h := (GExpansionRates.gr_signs_along d hst hA hc t ht).1
    change 0 < -((x t).Theta (Fin.last d.j))
    linarith
  exact hitTau_along_of_standing d hst hA.1 hA.2.1 hpos
    (GExpansionRates.gr_au_along d hst hA hc hμ0 hμ1 hμ hγ hKgam hν hg1 hν1 hC hKgKgam)
    hKg hs1 hs2 hCS

end GExpansionHit
end StageAux
end Skeleton
end AffineCore
