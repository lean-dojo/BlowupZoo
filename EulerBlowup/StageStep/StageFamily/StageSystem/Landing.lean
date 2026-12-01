/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.StageStep.StepRecords.Suppliers
import BoussinesqBlowup.StageStep.NextStage.StageFamily.Uniqueness
import EulerBlowup.StageStep.GrowthTailRing.SelectedMember
import EulerBlowup.StageStep.NextStage.ChainStep.Intervals
import Mathlib.Analysis.Real.Pi.Bounds

public import EulerBlowup.StageStep.StageFamily.ChainStep
import CAS.CEGA

/-!
# The window, landing and extension of the stage system

The stage system of the ring has a window run (`stageSystemR_window`), by a continuity argument
before the manoeuvre. A run that has not landed has a priori bounded length
(`stageSystemR_landed_aux_apriori`), so with a continuity argument over the whole run the runs land
(`stageSystemR_landed`). The landed run gives a full stage run that extends past its end
(`stageSystemR_extend`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

open BoussinesqBlowup.Layer

section StageFamily
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
  (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts)
  (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)

/-- Along a partial run of stage `k + 1` with positive steering schedule the slow rate `ϖ_k` is
nonnegative. -/
theorem stageSystemR_window_aux_varpiS_nonneg {pde : PDEIface g κc Pr} {K' : KOp}
    (T T' : TowerData g κc Pr) (k : ℕ)
    (c : Tower.ControlMember Tower.flatScheme) (β Λ a t : ℝ)
    (h : T.IsPartialRun pde K' T' k c β Λ a t) (hsteer : 0 < T.pl.steerSched (k + 1)) :
      0 ≤ T'.pl.varpiS k := by
  unfold Tower.TowerData.varpiS Tower.TowerData.psi0 LayerParams.psi0
  rw [(stageSystemR_window_aux_pr h).2.1]
  exact mul_nonneg (mul_nonneg hsteer.le (Real.rpow_nonneg (T'.pl.P (k + 1)).aPrev_pos.le _))
      (Real.sqrt_nonneg _)

/-- Before the manoeuvre starts, a nonnegative slow rate gives nonpositive slow time. -/
private theorem stageSystemR_aux_slow_nonpos {T' : TowerData g κc Pr} {k : ℕ} {t : ℝ}
    (hϖ : 0 ≤ T'.pl.varpiS k) (ht : t ≤ T'.pl.manStart (k + 1)) :
    T'.pl.slow k t ≤ 0 := by
  change T'.pl.varpiS k * (t - T'.pl.manStart (k + 1)) ≤ 0
  exact mul_nonpos_of_nonneg_of_nonpos hϖ (sub_nonpos.mpr ht)

/-- Continuity argument before the manoeuvre: if the records hold up to `t_k` and, whenever the
carried bounds hold up to a time `ts`, the closing step gives the records at `ts` and a little
beyond, then the records, the carried bounds and the extra clauses `X`, `G` hold at every time
before the manoeuvre. -/
private theorem stageSystemR_window_aux_regenLow {pde : PDEIface g κc Pr} {K' : KOp}
    (Cr Cε En Cn : ℝ → ℝ)
    (T T' : TowerData g κc Pr) (k : ℕ)
    (β Λ a : ℝ) (c : Tower.ControlMember Tower.flatScheme)
    (hsteer : 0 < T.pl.steerSched (k + 1)) (t₁ : ℝ)
    (hrun : T.IsPartialRun pde K' T' k c β Λ a t₁) (X G : ℝ → Prop)
    (hch : ∀ ts ∈ Icc (T.pl.t k) t₁,
      (T'.pl.manStart (k + 1) ≤ ts → (T'.pl.P (k + 1)).aPrev = T'.pl.frakAman k) →
      (T'.pl.manStart (k + 1) ≤ ts →
        (ts - T'.pl.manStart (k + 1)) * (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k) ≤ 3.8) →
      (∀ sv : ℝ, Evolution.Tower.Crossed T'.pl k sv → T'.pl.slow k ts ≤ sv + c.D + 1 / 20) →
      (∀ s ∈ Ico (T.pl.t k) ts, StageCarried Cn T T' k s ∧ G s) →
      StageRecords pde Cr Cε En T T' k ts ∧ StageCarried Cn T T' k ts ∧ X ts ∧ G ts ∧
        (∃ ε > 0, ∀ s ∈ Ico ts (ts + ε), s ≤ t₁ → StageCarried Cn T T' k s ∧ G s)) :
    ∀ s ∈ Icc (T.pl.t k) t₁, s < T'.pl.manStart (k + 1) → StageRecords pde Cr Cε En T T' k s ∧
    StageCarried Cn T T' k s ∧ X s ∧ G s := by
  have hϖnn : 0 ≤ T'.pl.varpiS k :=
    stageSystemR_window_aux_varpiS_nonneg T T' k c β Λ a t₁ hrun hsteer
  set m := T'.pl.manStart (k + 1)
  have hovLow : ∀ ts, ts ≤ m → ∀ sv, Evolution.Tower.Crossed T'.pl k sv →
      T'.pl.slow k ts ≤ sv + c.D + 1 / 20 := by
    intro ts hts sv hcr
    have : T'.pl.slow k ts ≤ 0 := stageSystemR_aux_slow_nonpos hϖnn hts
    linarith [hcr.1, c.pos]
  have chLow : ∀ ts ∈ Icc (T.pl.t k) t₁, ts < m →
      (∀ s ∈ Ico (T.pl.t k) ts, StageCarried Cn T T' k s ∧ G s) →
      StageRecords pde Cr Cε En T T' k ts ∧ StageCarried Cn T T' k ts ∧ X ts ∧ G ts ∧
        (∃ ε > 0, ∀ s ∈ Ico ts (ts + ε), s ≤ t₁ → StageCarried Cn T T' k s ∧ G s) :=
          fun ts hts hlt' hw ↦
    hch ts hts (fun h ↦ absurd h (not_le.mpr hlt')) (fun h ↦ absurd h (not_le.mpr hlt'))
      (hovLow ts hlt'.le) hw
  have low : ∀ s ∈ Icc (T.pl.t k) t₁, s < m → StageRecords pde Cr Cε En T T' k s ∧
      StageCarried Cn T T' k s ∧ X s ∧ G s := by
    refine Tower.theoremH_bootstrap_aux_induction (T.pl.t k) t₁
      (fun s ↦ s < m → StageRecords pde Cr Cε En T T' k s ∧ StageCarried Cn T T' k s ∧ X s ∧ G s)
        (fun t ht hw hlt' ↦ ?_) (fun t ht hw ↦ ?_)
    · have h := chLow t ht hlt' (fun s hs ↦
          ⟨(hw s hs (lt_trans hs.2 hlt')).2.1, (hw s hs (lt_trans hs.2 hlt')).2.2.2⟩)
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    · by_cases hlt' : t < m
      · obtain ⟨ε, hε, hopen⟩ := (chLow t ⟨ht.1, ht.2.le⟩ hlt'
          (fun s hs ↦ ⟨(hw s ⟨hs.1, hs.2.le⟩ (lt_trans hs.2 hlt')).2.1,
            (hw s ⟨hs.1, hs.2.le⟩ (lt_trans hs.2 hlt')).2.2.2⟩)).2.2.2.2
        refine ⟨ε, hε, fun s hs hsb hsm ↦ ?_⟩
        have hwall : ∀ s' ∈ Ico (T.pl.t k) s, StageCarried Cn T T' k s' ∧ G s' := by grind
        have h := chLow s ⟨ht.1.trans hs.1, hsb⟩ hsm hwall
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
      · exact ⟨1, one_pos, fun s hs _ hsm ↦ absurd (lt_of_le_of_lt hs.1 hsm) hlt'⟩
  exact low

/-- The largest and the smallest steering rate of stage `k + 1` are positive and ordered. -/
private theorem stageSystemR_aux_steerRates {T : TowerData g κc Pr} {k : ℕ} (hκ : 0 < κc)
    (hAflat : 0 < T.pl.Aflat k) (hsteer : 0 < T.pl.steerSched (k + 1)) :
    0 < T.pl.steerSched (k + 1) * (κc * Real.exp 0.123 * T.pl.Aflat k) ^ (1 / 6 : ℝ) ∧
    0 < T.pl.steerSched (k + 1) * (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ) ∧
    T.pl.steerSched (k + 1) * (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ) ≤
      T.pl.steerSched (k + 1) * (κc * Real.exp 0.123 * T.pl.Aflat k) ^ (1 / 6 : ℝ) := by
  refine ⟨mul_pos hsteer (Real.rpow_pos_of_pos (by positivity) _),
    mul_pos hsteer (Real.rpow_pos_of_pos (by positivity) _), ?_⟩
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ (by norm_num)) hsteer.le
  have : Real.exp (-(1e-6 : ℝ)) ≤ Real.exp 0.123 := Real.exp_le_exp.mpr (by norm_num)
  nlinarith [hκ, hAflat, mul_pos hκ hAflat]

/-- The window of the ring stage system: from a ring state through stage `k` and a closing step that
supplies the records inside the horizon, there is a regular partial run `W` up to its manoeuvre
start `tW ≤ t_k + 1.09/σ_{k-1}`, with the base conditions, the new nodes parked at the centre, and
the stage records, the carried bounds and `|κ_C| ≤ 2κ_c` before `tW`. -/
theorem stageSystemR_window
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (pn : LayerParams)
    (hINIT : ∃ T₀ : TowerData g κc Pr, T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T₀ k
      c pn.β pn.Λ pn.aPrev (T.pl.t k) ∧
      T₀.BaseOKRing Cn b ∧ T₀.RunRegular k (T.pl.t k) ∧ T₀.pl.manStart (k + 1) = T.pl.t k + 1)
    (Γ : Evolution.StepConsts k)
    (hSF : ∀ (T' : TowerData g κc Pr) (t₀ : ℝ), T.pl.t k ≤ t₀ →
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev t₀ →
      T'.BaseOKRing Cn b → T'.RunRegular k t₀ →
      (∀ v ∈ Icc 0 t₀, |deriv T'.pl.ψ v| ≤ 1) →
      (∀ s ∈ Icc (T.pl.t k) t₀, StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k
        s ∧ StageCarried Cn T T' k s) →
      (T.pl.t k < t₀ → ∀ t ∈ Icc (T.pl.t k) t₀, |(T'.nbg (k + 1) t₀).kappaC t| ≤ 2 * κc) →
      Evolution.NotLandedBefore T' k c t₀ →
      Evolution.StepFacts K χ₀ hχ T T' b k pn c t₀ Γ ∧
      Evolution.SolvesStagePre K χ₀ hχ T T' b k pn c t₀ Γ ∧
      Evolution.SolvesStagePost K χ₀ hχ T T' b k pn c t₀ Γ)
    (hPSI1 : ∀ (T' : TowerData g κc Pr) (t : ℝ),
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev t →
      T'.BaseOKRing Cn b → T'.RunRegular k t →
      t ≤ T.pl.t k + (1.09 / T.pl.sigmaFlat (k - 1) +
        3.75 / (T.pl.steerSched (k + 1) *
          (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ))) →
      (∀ s ∈ Icc (T.pl.t k) t, StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k
        s ∧ StageCarried Cn T T' k s) →
      ∀ v ∈ Icc 0 t, |deriv T'.pl.ψ v| ≤ 1)
    (δ : ℝ) (hδ : 0 < δ)
    (hSTEP : ∀ (T' : TowerData g κc Pr) (t₀ ηs : ℝ), 0 < ηs → ηs ≤ δ → T.pl.t k ≤ t₀ →
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev t₀ →
      T'.BaseOKRing Cn b → T'.RunRegular k t₀ →
      (∀ j, k + 2 ≤ j → ∀ t, T.pl.t k < t → t ≤ t₀ → T'.node j t = T'.xc t) →
      (t₀ < T'.pl.manStart (k + 1) → t₀ + ηs ≤ T'.pl.manStart (k + 1)) →
      Evolution.StepFacts K χ₀ hχ T T' b k pn c t₀ Γ →
      Evolution.SolvesStagePre K χ₀ hχ T T' b k pn c t₀ Γ →
      Evolution.SolvesStagePost K χ₀ hχ T T' b k pn c t₀ Γ →
      ∃ (T'' : TowerData g κc Pr) (δ' : ℝ), 0 < δ' ∧ δ' ≤ ηs ∧
        T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T'' k c pn.β pn.Λ pn.aPrev
          (t₀ + δ') ∧ T''.BaseOKRing Cn b ∧
        T''.RunRegular k (t₀ + δ') ∧
        (∀ j, k + 2 ≤ j → ∀ t, T.pl.t k < t → t ≤ t₀ + δ' → T''.node j t = T''.xc t) ∧
        (t₀ + δ' < T''.pl.manStart (k + 1) → t₀ + δ' + 1 ≤ T''.pl.manStart (k + 1)) ∧
        Evolution.RunsAgreeUpTo T'' T' k t₀ ∧ (δ' = ηs ∨ Evolution.SwitchAt T'' k c (t₀ + δ')))
    (hCH : ∀ (T' : TowerData g κc Pr) (t₁ : ℝ),
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev t₁ →
      T'.BaseOKRing Cn b → T'.RunRegular k t₁ →
      t₁ ≤ T.pl.t k + (1.09 / T.pl.sigmaFlat (k - 1) +
        3.75 / (T.pl.steerSched (k + 1) *
          (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ))) →
      ∀ ts ∈ Icc (T.pl.t k) t₁, (T'.pl.manStart (k + 1) ≤ ts → pn.aPrev = T'.pl.frakAman k) →
      (T'.pl.manStart (k + 1) ≤ ts →
        (ts - T'.pl.manStart (k + 1)) * (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k) ≤ 3.8) →
      (∀ sv : ℝ, Evolution.Tower.Crossed T'.pl k sv → T'.pl.slow k ts ≤ sv + c.D + 1 / 20) →
      (∀ s ∈ Ico (T.pl.t k) ts, StageCarried Cn T T' k s ∧ GwClause T T' k pn.Λ s) →
      StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k ts ∧
      StageCarried Cn T T' k ts ∧
        T'.LnodeGrow Cd (k + 1) (T'.pl.tIn (k + 1)) ts ∧
        TowerEstimates.TowerData.ClassFacts T'.pl k ts ∧
        (∃ (Cring : ℕ → ℝ) (εring : ℝ), RInputsRing (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T T' b
          Kc k c pn.β pn.Λ pn.aPrev ts Cn Cε Cring εring ∧
          ∀ m, 1 ≤ m → m ≤ k → 0 < Cring m ∧ 2 * Cring m ≤ (T'.pl.P m).gauge (Cn (T'.pl.P m).β)) ∧
        StageExitRing T k T' ts ∧
        (∀ m, 1 ≤ m → m ≤ k → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cn m ts) ∧
        (T'.pl.manStart (k + 1) ≤ ts → DressedManoeuvreRing T' k ts t₁) ∧
        (T'.pl.manStart (k + 1) ≤ ts →
          ∀ s' ∈ Icc 0 (T'.pl.slow k ts), |T'.pl.realEps1 k s'| ≤ 0.0015 ∧ |T'.pl.realEps2 k s'| ≤
            0.0015 ∧ |T'.pl.realEps3 k s'| ≤ 0.0015 ∧ |T'.pl.realLam k s'| ≤ 3.2e-4 ∧
            |T'.pl.realEta k s'| ≤ 1e-10) ∧
        (T.pl.t k < ts → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cn k ts) ∧
        (T'.pl.manStart (k + 1) ≤ ts → ∀ u ∈ Icc (T'.pl.manStart (k + 1)) ts,
          0 < T'.pl.growth (k + 1) u ∧ (1 - 0.47) * T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ≤
            T'.pl.growth (k + 1) u) ∧
        (∀ u ∈ Icc (T.pl.t k) ts, T'.pl.growth (k + 1) u ≤ Real.exp (1 / 2) * Real.exp pn.Λ) ∧
          StageWindowRing T k T' ts ∧
          (T.pl.t k < ts → ∀ t ∈ Icc (T.pl.t k) ts,
            |(T'.nbg (k + 1) ts).kappaC t / (κc * T'.conjFactor (k + 1) t) - 1| ≤ 1e-6 ∧
            |(T'.nbg (k + 1) ts).kappaC t| ≤ 2 * κc) ∧
        GwClause T T' k pn.Λ ts ∧
        (∃ ε > 0, ∀ s ∈ Ico ts (ts + ε), s ≤ t₁ → StageCarried Cn T T' k s ∧
          GwClause T T' k pn.Λ s))
    :
    ∃ (W : TowerData g κc Pr) (tW : ℝ), T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K W k
      c pn.β pn.Λ pn.aPrev tW ∧ W.BaseOKRing Cn b ∧
      W.RunRegular k tW ∧ (∀ j, k + 2 ≤ j → ∀ t, T.pl.t k < t → t ≤ tW → W.node j t = W.xc t) ∧
      W.pl.manStart (k + 1) = tW ∧
      (∀ s ∈ Ico (T.pl.t k) tW, StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T W k
        s ∧ StageCarried Cn T W k s ∧
        (T.pl.t k < s → ∀ t ∈ Icc (T.pl.t k) s, |(W.nbg (k + 1) s).kappaC t| ≤ 2 * κc)) ∧
      tW ≤ T.pl.t k + 1.09 / T.pl.sigmaFlat (k - 1) := by
  have hk : 1 ≤ k := hD.hk
  have hκ : 0 < κc := hD.kpos
  have hSR := hD.state.1
  have hmonoOn : MonotoneOn T.pl.t {i | i ≤ k} := hSR.t_mono.monotoneOn
  have ht0 : 0 ≤ T.pl.t k := sfR_book_aux_t_nonneg hSR k le_rfl
  have h01 : 0 ≤ T.pl.tIn 1 := by unfold Tower.TowerData.tIn; simp [hSR.t_zero]
  have hAflat : 0 < T.pl.Aflat k := hSR.Aflat_pos k le_rfl
  have hsteer : 0 < T.pl.steerSched (k + 1) :=
    sfR_book_aux_steerSched_pos hSR hκ (k + 1) (by omega) le_rfl
  set ϖmax := T.pl.steerSched (k + 1) * (κc * Real.exp 0.123 * T.pl.Aflat k) ^ (1 / 6 : ℝ)
  set ϖmin := T.pl.steerSched (k + 1) * (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ)
  obtain ⟨hmaxpos, hminpos, hminmax⟩ : 0 < ϖmax ∧ 0 < ϖmin ∧ ϖmin ≤ ϖmax :=
    stageSystemR_aux_steerRates hκ hAflat hsteer
  set ηs := min (min δ (0.05 / ϖmax)) 1
  have hηpos : 0 < ηs := lt_min (lt_min hδ (div_pos (by norm_num) hmaxpos)) one_pos
  have hηδ : ηs ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hη1 : ηs ≤ 1 := min_le_right _ _
  have hηH : ηs ≤ 3.75 / ϖmin := by
    have h1 : ηs ≤ 0.05 / ϖmax := (min_le_left _ _).trans (min_le_right _ _)
    have h2 : 0.05 / ϖmax ≤ 0.05 / ϖmin := div_le_div_of_nonneg_left (by norm_num) hminpos hminmax
    have h3 : 0.05 / ϖmin ≤ 3.75 / ϖmin := div_le_div_of_nonneg_right (by norm_num) hminpos.le
    linarith
  set B := T.pl.t k + 1.09 / T.pl.sigmaFlat (k - 1) with hB_def
  have hBk : T.pl.t k ≤ B := by
    have : 0 ≤ 1.09 / T.pl.sigmaFlat (k - 1) := div_nonneg (by norm_num) (Real.sqrt_nonneg _)
    linarith
  have hNL : ∀ (T' : TowerData g κc Pr) (t : ℝ),
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev t →
      t ≤ T'.pl.manStart (k + 1) → Evolution.NotLandedBefore T' k c t := by
    intro T' t hrun ht sv hsv
    have hϖ := stageSystemR_window_aux_varpiS_nonneg T T' k c _ _ _ _ hrun hsteer
    have : T'.pl.manStart (k + 1) ≤ T'.pl.ofSlow k (sv + c.D) := by
      unfold Tower.TowerData.ofSlow; have :=
        div_nonneg (by linarith [hsv.1, c.pos] : 0 ≤ sv + c.D) hϖ; linarith
    exact ht.trans this
  obtain ⟨T₀, hrun₀, hB₀, hreg₀, hms₀⟩ := hINIT
  let good : TowerData g κc Pr × ℝ → Prop := fun p ↦ T.pl.t k ≤ p.2 ∧
    T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K p.1 k c pn.β pn.Λ pn.aPrev p.2 ∧
      p.1.BaseOKRing Cn b ∧ p.1.RunRegular k p.2 ∧
    (∀ j, k + 2 ≤ j → ∀ t, T.pl.t k < t → t ≤ p.2 → p.1.node j t = p.1.xc t) ∧
    (p.2 < p.1.pl.manStart (k + 1) → p.2 + 1 ≤ p.1.pl.manStart (k + 1)) ∧
    (∀ s ∈ Icc (T.pl.t k) p.2, s < p.1.pl.manStart (k + 1) →
      StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T p.1 k s ∧
      StageCarried Cn T p.1 k s ∧
      (T.pl.t k < s → ∀ t ∈ Icc (T.pl.t k) s, |(p.1.nbg (k + 1) s).kappaC t| ≤ 2 * κc)) ∧
    p.2 ≤ B + ηs
  let landed : TowerData g κc Pr × ℝ → Prop := fun p ↦ p.1.pl.manStart (k + 1) ≤ p.2
  obtain ⟨⟨T₁, t₁⟩, ⟨_, hrun₁, hB₁, hreg₁, hfree₁, -, hrec₁, _⟩, hl⟩ :=
    Tower.stageSystem_extend_aux_iterate good landed (fun p ↦ p.2)
      (fun p ↦ @ite ℕ (p.1.pl.manStart (k + 1) ≤ p.2) (Classical.dec _) 1 0)
      ηs (1.09 / T.pl.sigmaFlat (k - 1)) (T.pl.t k) hηpos
      (fun p _ ↦ (Tower.stageSystem_extend_aux_ind_le_one).trans (by norm_num))
      (fun p hg hnl ↦ by
        obtain ⟨hkt, _, _, _, -, -, hrec, -⟩ := hg
        have hlt : p.2 < p.1.pl.manStart (k + 1) := not_le.mp hnl
        exact Tower.stepFacts_suppliers_aux_sd_win (hrec p.2 ⟨hkt, le_rfl⟩ hlt).1.2.1 hk hlt)
      (fun p hg hnl ↦ by
        obtain ⟨hkt, hrun, hB, hreg, hfree, hmar, hrec, hbd⟩ := hg
        have hlt : p.2 < p.1.pl.manStart (k + 1) := not_le.mp hnl
        have hrc : ∀ s ∈ Icc (T.pl.t k) p.2,
            StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T p.1 k s ∧
            StageCarried Cn T p.1 k s :=
          fun s hs ↦ ⟨(hrec s hs (lt_of_le_of_lt hs.2 hlt)).1,
            (hrec s hs (lt_of_le_of_lt hs.2 hlt)).2.1⟩
        have hnl' := hNL p.1 p.2 hrun hlt.le
        have hlenp : p.2 ≤ T.pl.t k + (1.09 / T.pl.sigmaFlat (k - 1) +
            3.75 / (T.pl.steerSched (k + 1) *
              (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ))) :=
          (hbd.trans (add_le_add hB_def.le hηH)).trans_eq (add_assoc _ _ _)
        have hKC : T.pl.t k < p.2 → ∀ t ∈ Icc (T.pl.t k) p.2,
              |(p.1.nbg (k + 1) p.2).kappaC t| ≤ 2 * κc :=
          (hrec p.2 ⟨hkt, le_rfl⟩ hlt).2.2
        obtain ⟨hF, hPre, hPost⟩ :=
            hSF p.1 p.2 hkt hrun hB hreg (hPSI1 p.1 p.2 hrun hB hreg hlenp hrc) hrc hKC hnl'
        obtain ⟨T'', δ', hδ'0, hδ'η, hrun'', hB'', hreg'', hfree'', hmar'', _, hsw⟩ :=
          hSTEP p.1 p.2 ηs hηpos hηδ hkt hrun hB hreg hfree (fun hlt ↦ by
            linarith [hmar hlt, hη1]) hF hPre hPost
        have hpB : p.2 ≤ B := by
          have h := Tower.stepFacts_suppliers_aux_sd_win (hrc p.2 ⟨hkt, le_rfl⟩).1.2.1 hk hlt
          rw [hB_def]; exact h
        have hlen'' : p.2 + δ' ≤ T.pl.t k + (1.09 / T.pl.sigmaFlat (k - 1) + 3.75 / ϖmin) := by
          linarith
        have hrec'' := stageSystemR_window_aux_regenLow Cr Cε En Cn T T'' k pn.β pn.Λ pn.aPrev c
              hsteer (p.2 + δ') hrun''
          (fun ts ↦ T''.LnodeGrow Cd (k + 1) (T''.pl.tIn (k + 1)) ts ∧
            TowerEstimates.TowerData.ClassFacts T''.pl k ts ∧
            (∃ (Cring : ℕ → ℝ) (εring : ℝ),
              RInputsRing (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T T'' b Kc k c pn.β pn.Λ
              pn.aPrev ts Cn Cε Cring εring ∧
              ∀ m, 1 ≤ m → m ≤ k → 0 < Cring m ∧
              2 * Cring m ≤ (T''.pl.P m).gauge (Cn (T''.pl.P m).β)) ∧
            StageExitRing T k T'' ts ∧
            (∀ m, 1 ≤ m → m ≤ k → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T'' Cn m ts) ∧
            (T''.pl.manStart (k + 1) ≤ ts → DressedManoeuvreRing T'' k ts (p.2 + δ')) ∧
            (T''.pl.manStart (k + 1) ≤ ts →
              ∀ s' ∈ Icc 0 (T''.pl.slow k ts), |T''.pl.realEps1 k s'| ≤ 0.0015 ∧
              |T''.pl.realEps2 k s'| ≤ 0.0015 ∧ |T''.pl.realEps3 k s'| ≤ 0.0015 ∧
              |T''.pl.realLam k s'| ≤ 3.2e-4 ∧ |T''.pl.realEta k s'| ≤ 1e-10) ∧
            (T.pl.t k < ts → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T'' Cn k ts) ∧
            (T''.pl.manStart (k + 1) ≤ ts → ∀ u ∈ Icc (T''.pl.manStart (k + 1)) ts,
              0 < T''.pl.growth (k + 1) u ∧
              (1 - 0.47) * T''.pl.growth (k + 1) (T''.pl.manStart (k + 1)) ≤
              T''.pl.growth (k + 1) u) ∧
            (∀ u ∈ Icc (T.pl.t k) ts, T''.pl.growth (k + 1) u ≤ Real.exp (1 / 2) * Real.exp pn.Λ) ∧
            StageWindowRing T k T'' ts ∧
            (T.pl.t k < ts → ∀ t ∈ Icc (T.pl.t k) ts,
              |(T''.nbg (k + 1) ts).kappaC t / (κc * T''.conjFactor (k + 1) t) - 1| ≤ 1e-6 ∧
              |(T''.nbg (k + 1) ts).kappaC t| ≤ 2 * κc)) (fun ts ↦ GwClause T T'' k pn.Λ ts)
          (fun ts hts ham hel hov hw ↦
              ((fun h5 ↦
                ⟨h5.1, h5.2.1, ⟨h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2.1, h5.2.2.2.2.2.1,
                  h5.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.2.1,
                  h5.2.2.2.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.2.2.2.2.1,
                  h5.2.2.2.2.2.2.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
              h5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩)
              (hCH T'' (p.2 + δ') hrun'' hB'' hreg'' hlen'' ts hts
            (fun hms ↦ ((stageSystemR_window_aux_pr hrun'').2.2.2.2).symm.trans (ham hms)) hel
              hov hw)))
        refine ⟨⟨T'', p.2 + δ'⟩, ⟨by linarith, hrun'', hB'', hreg'', hfree'', hmar'', fun s hs hsm ↦
              ⟨(hrec'' s hs hsm).1, (hrec'' s hs hsm).2.1,
          fun htk t ht ↦ ((hrec'' s hs hsm).2.2.1.2.2.2.2.2.2.2.2.2.2.2 htk t ht).2⟩,
              by linarith⟩, ?_, ?_⟩
        · change (@ite ℕ (p.1.pl.manStart (k + 1) ≤ p.2) (Classical.dec _) 1 0) ≤
            (@ite ℕ (T''.pl.manStart (k + 1) ≤ p.2 + δ') (Classical.dec _) 1 0)
          rw [ite_eq_right hnl]; exact Nat.zero_le _
        · rcases hsw with h | h
          · left; change p.2 + δ' = p.2 + ηs; rw [h]
          · right
            refine ⟨show p.2 < p.2 + δ' by linarith, ?_⟩
            have hland'' : T''.pl.manStart (k + 1) ≤ p.2 + δ' := by
              have hϖ := stageSystemR_window_aux_varpiS_nonneg T T'' k c _ _ _ _ hrun'' hsteer
              have hge : ∀ s, 0 ≤ s → T''.pl.manStart (k + 1) ≤ T''.pl.ofSlow k s := fun s hs ↦ by
                unfold Tower.TowerData.ofSlow; have := div_nonneg hs hϖ; linarith
              have hsw' : p.2 + δ' = T''.pl.manStart (k + 1) ∨
                    (∃ sv : ℝ, Evolution.Tower.Crossed T''.pl k sv ∧
                      p.2 + δ' = T''.pl.ofSlow k sv) ∨
                  (∃ sv : ℝ, Evolution.Tower.Crossed T''.pl k sv ∧
                    p.2 + δ' = T''.pl.ofSlow k (sv + c.D)) := h
              rcases hsw' with h1 | ⟨sv, hsv, h1⟩ | ⟨sv, hsv, h1⟩
              · exact h1.symm.le
              · rw [h1]; exact hge sv hsv.1.le
              · rw [h1]; exact hge _ (by linarith [hsv.1, c.pos])
            change (@ite ℕ (p.1.pl.manStart (k + 1) ≤ p.2) (Classical.dec _) 1 0) <
              (@ite ℕ (T''.pl.manStart (k + 1) ≤ p.2 + δ') (Classical.dec _) 1 0)
            rw [ite_eq_right hnl, ite_eq_left hland'']; exact Nat.zero_lt_one)
      ⟨T₀, T.pl.t k⟩
      ⟨le_rfl, hrun₀, hB₀, hreg₀, fun j _ t ht1 ht2 ↦ absurd ht2 (not_le.mpr ht1), fun _ ↦ by
        rw [hms₀], fun s hs hsm ↦ by
          have hs' : s = T.pl.t k := le_antisymm hs.2 hs.1
          subst hs'
          have hlt₀ := (stageSystemR_window_aux_pr hrun₀).2.2.2.1
          have h := hCH T₀ (T.pl.t k) hrun₀ hB₀ hreg₀
            (by linarith)
            (T.pl.t k) ⟨le_rfl, le_rfl⟩ (fun h ↦ absurd h (not_le.mpr hlt₀)) (fun h ↦
              absurd h (not_le.mpr hlt₀))
            (fun sv hsv ↦ by
              have hϖ0 := stageSystemR_window_aux_varpiS_nonneg T T₀ k c _ _ _ _ hrun₀ hsteer
              have : T₀.pl.slow k (T.pl.t k) ≤ 0 :=
                stageSystemR_aux_slow_nonpos hϖ0 hlt₀.le
              linarith [hsv.1, c.pos])
            (fun u hu ↦ absurd hu.2 (not_lt.mpr hu.1))
          exact ⟨h.1, h.2.1, fun htk ↦ absurd htk (lt_irrefl _)⟩, by linarith⟩
      le_rfl
  set tW := T₁.pl.manStart (k + 1)
  have hl' : tW ≤ t₁ := hl
  have hltW : T.pl.t k < tW := (stageSystemR_window_aux_pr hrun₁).2.2.2.1
  have hdiff : DifferentiableAt ℝ T₁.pl.ψ tW := by
    rcases hl'.lt_or_eq with hlt | heq
    · have hsm : ContDiffOn ℝ ∞ T₁.pl.ψ (Icc 0 t₁) := hrun₁.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hd := (hsm.differentiableOn (by simp)) tW ⟨by linarith, hl'⟩
      exact hd.differentiableAt (Icc_mem_nhds (by linarith) hlt)
    · rw [heq]; exact hrun₁.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1
  have hrunW := Tower.isPartialRun_restrict K hK χ₀ hχ η T T₁ b k c t₁ tW hrun₁ hmonoOn h01
      ⟨hltW.le, hl'⟩ hdiff
  have hregW : T₁.RunRegular k tW := hreg₁.mono hl'
  refine ⟨T₁, tW, hrunW, hB₁, hregW, fun j hj t ht1 ht2 ↦ hfree₁ j hj t ht1 (ht2.trans hl'), rfl,
    fun s hs ↦ hrec₁ s ⟨hs.1, hs.2.le.trans hl'⟩ hs.2, ?_⟩
  by_contra hcon; push Not at hcon
  set s := max (T.pl.t k) ((B + tW) / 2)
  have hs1 : T.pl.t k ≤ s := le_max_left _ _
  have hs2 : s < tW := max_lt hltW (by linarith)
  have hsB : B < s := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have h := Tower.stepFacts_suppliers_aux_sd_win (hrec₁ s ⟨hs1, hs2.le.trans hl'⟩ hs2).1.2.1 hk hs2
  rw [hB_def] at hsB; linarith

/-- Along a partial run the flat amplitude `A_flat` and rate `σ_flat` of stage `k` are those of
`T`. -/
private theorem stageSystemR_landed_aux_aflat_eq {pde : PDEIface g κc Pr} {K' : KOp}
    (T T' : TowerData g κc Pr) (k : ℕ) (c : Tower.ControlMember Tower.flatScheme) (β Λ a t₁ : ℝ)
    (hmono : T.pl.t (k - 1) ≤ T.pl.t k) (hrun : T.IsPartialRun pde K' T' k c β Λ a t₁) :
    T'.pl.Aflat k = T.pl.Aflat k ∧ T'.pl.sigmaFlat k = T.pl.sigmaFlat k := by
  have hag := (stageSystemR_window_aux_pr hrun).1
  have hAf : T'.pl.Aflat k = T.pl.Aflat k := by
    unfold Tower.TowerData.Aflat Tower.TowerData.Agrad Tower.TowerData.xi Tower.TowerData.xiN
        Tower.TowerData.Theta
        Tower.TowerData.growth
      Tower.TowerData.ramp Tower.TowerData.N Tower.TowerData.tIn
    have ht : ∀ m, m ≤ k → T'.pl.t m = T.pl.t m := fun m hm ↦ (hag.times m hm).1
    have hP : ∀ m, m ≤ k → T'.pl.P m = T.pl.P m := fun m hm ↦ (hag.params m hm).1
    have hX : T'.pl.X k (T.pl.t k) = T.pl.X k (T.pl.t k) :=
      (hag.fields k le_rfl (T.pl.t k) le_rfl).2.2.2
    have hR : T'.pl.Rhat k (T.pl.t k) (T.pl.t (k - 1)) = T.pl.Rhat k (T.pl.t k) (T.pl.t (k - 1)) :=
      (hag.kin k le_rfl _ hmono _ le_rfl).2
    have hψ : T'.pl.ψ (T.pl.t k) = T.pl.ψ (T.pl.t k) := hag.control _ le_rfl
    rw [ht k le_rfl, ht (k - 1) (Nat.sub_le k 1), hag.base, hX, hR, hψ, hP k le_rfl]
    split_ifs with h0 h1 <;> first | rfl | (rw [hP (k - 1) (Nat.sub_le k 1)])
  exact ⟨hAf, by unfold Tower.TowerData.sigmaFlat; rw [hAf]⟩

/-- Algebra of the slow clock: with the gradient at the manoeuvre start within `e^(0.123)` of
`A_flat`, `ψ₀ σ_flat ≤ e^(5·10⁻⁷) ϖ_k` and `ϖ_k` lies between the steering schedule times
`(κ_c e^(-10⁻⁶) A_flat)^(1/6)` and `(κ_c e^(0.123) A_flat)^(1/6)`. -/
private theorem stageSystemR_landed_aux_clock_alg {pde : PDEIface g κc Pr} {K' : KOp}
    (T T' : TowerData g κc Pr) (k : ℕ) (c : Tower.ControlMember Tower.flatScheme)
    (β Λ a t₁ : ℝ) (hκ : 0 < κc)
    (hsteer : 0 < T.pl.steerSched (k + 1)) (hAflat : 0 < T.pl.Aflat k)
    (hmono : T.pl.t (k - 1) ≤ T.pl.t k)
    (hrun : T.IsPartialRun pde K' T' k c β Λ a t₁)
    (haP : (T'.pl.P (k + 1)).aPrev = T'.pl.frakAman k)
    (hwin : Real.exp (-(1e-6 : ℝ)) ≤ T'.pl.Agrad k (T'.pl.manStart (k + 1)) / T'.pl.Aflat k ∧
      T'.pl.Agrad k (T'.pl.manStart (k + 1)) / T'.pl.Aflat k ≤ Real.exp 0.123) :
    T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k ≤ Real.exp (5e-7) * T'.pl.varpiS k ∧
      (T.pl.steerSched (k + 1) * (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ)) ≤
        T'.pl.varpiS k ∧ T'.pl.varpiS k ≤
        (T.pl.steerSched (k + 1) * (κc * Real.exp 0.123 * T.pl.Aflat k) ^ (1 / 6 : ℝ)) ∧
        0 < T'.pl.varpiS k := by
  obtain ⟨hAf, hσf⟩ := stageSystemR_landed_aux_aflat_eq T T' k c β Λ a t₁ hmono hrun
  exact Tower.varpiS_bounds_of_window T.pl T'.pl k hκ hsteer hAflat hAf hσf haP
      (stageSystemR_window_aux_pr hrun).2.1 hwin

/-- A priori length of a run that has not landed: before it lands, every time `t` of the run is at
most `t_k + 1.09/σ_{k-1} + 3.7 / (steerSched (κ_c e^(-10⁻⁶) A_flat)^(1/6))`, and after the manoeuvre
start `ϖ_k (t - manStart) ≤ 3.7`. -/
private theorem stageSystemR_landed_aux_apriori {pde : PDEIface g κc Pr} {K' : KOp}
    (Cr Cε En : ℝ → ℝ)
    (T T' : TowerData g κc Pr) (k : ℕ) (β Λ a : ℝ)
    (hk : 1 ≤ k) (hmono : T.pl.t (k - 1) ≤ T.pl.t k) (hκ : 0 < κc)
    (c : Tower.ControlMember Tower.flatScheme) (t : ℝ)
    (hsteer : 0 < T.pl.steerSched (k + 1)) (hAflat : 0 < T.pl.Aflat k)
    (hkt : T.pl.t k ≤ t) (hrun : T.IsPartialRun pde K' T' k c β Λ a t)
    (hrec : ∀ s ∈ Ico (T.pl.t k) t, StageRecords pde Cr Cε En T T' k s)
    (hnl : Evolution.NotLandedBefore T' k c t)
    (haP : T'.pl.manStart (k + 1) ≤ t → (T'.pl.P (k + 1)).aPrev = T'.pl.frakAman k)
    (hdich : ∀ t' ∈ Ico (T'.pl.manStart (k + 1)) t, 0 < T'.pl.varpiS k →
      (∀ s' ∈ Icc 0 (T'.pl.slow k t'),
        overTilt (T'.pl.psi0 (k + 1)) (flatControl s') (T'.pl.childC k (T'.pl.ofSlow k s')) < 1) ∨
        (∃ sv, Evolution.Tower.Crossed T'.pl k sv ∧ T'.pl.ofSlow k sv ≤ t')) :
    t ≤ T.pl.t k + 1.09 / T.pl.sigmaFlat (k - 1) +
      3.7 / (T.pl.steerSched (k + 1) * (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ)) ∧
      (T'.pl.manStart (k + 1) ≤ t → T'.pl.varpiS k * (t - T'.pl.manStart (k + 1)) ≤ 3.7) := by
  have hlt : T.pl.t k < T'.pl.manStart (k + 1) := (stageSystemR_window_aux_pr hrun).2.2.2.1
  have hminpos :
      0 <
      (T.pl.steerSched (k + 1) * (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ)) := by
    positivity
  refine sfR_rec_aux_apriori hk c t _ hminpos hkt hlt (fun s hs ↦ (hrec s hs).2.1) hnl
      (fun hmslt ↦ ?_) hdich
  set u₀ := (T'.pl.manStart (k + 1) + t) / 2 with hu₀
  have hwinA :=
    Tower.stepFacts_suppliers_aux_sc_window
      (hrec u₀ ⟨by rw [hu₀]; linarith, by rw [hu₀]; linarith⟩).1
        (T'.pl.manStart (k + 1))
    ⟨hlt.le, by rw [hu₀]; linarith⟩
  exact (stageSystemR_landed_aux_clock_alg T T' k c β Λ a t hκ hsteer hAflat hmono hrun
      (haP hmslt.le) hwinA).2.1

/-- Continuity argument over the whole run: if the records hold up to `t_k` and the closing step
extends them past every time `ts` inside the horizon, then records, carried bounds and the clauses
`X`, `G` hold on all of `[t_k, t₁]`. The step cap is measured from a reference time `t₀ ≤ t₁`;
no lower bound on `t₀` relative to `t_k` is needed. -/
private theorem stageSystemR_landed_aux_regen {pde : PDEIface g κc Pr} {K' : KOp}
    (Cr Cε En Cn : ℝ → ℝ)
    (T T' : TowerData g κc Pr) (k : ℕ)
    (β Λ a : ℝ) (c : Tower.ControlMember Tower.flatScheme) (hκ : 0 < κc)
    (hmono : T.pl.t (k - 1) ≤ T.pl.t k)
    (hsteer : 0 < T.pl.steerSched (k + 1)) (hAflat : 0 < T.pl.Aflat k) (t₀ t₁ : ℝ)
    (ht₀ : t₀ ≤ t₁)
    (hrun : T.IsPartialRun pde K' T' k c β Λ a t₁)
    (hcap : t₁ - t₀ ≤
      0.05 / (T.pl.steerSched (k + 1) * (κc * Real.exp 0.123 * T.pl.Aflat k) ^ (1 / 6 : ℝ)))
    (hslow0 : T'.pl.manStart (k + 1) ≤ t₀ → T'.pl.varpiS k * (t₀ - T'.pl.manStart (k + 1)) ≤ 3.7)
    (hnl0 : ∀ sv, Evolution.Tower.Crossed T'.pl k sv → T'.pl.slow k t₀ ≤ sv + c.D)
    (X G : ℝ → Prop)
    (ham : (∀ s ∈ Ico (T.pl.t k) (T'.pl.manStart (k + 1)), s ≤ t₁ →
      StageRecords pde Cr Cε En T T' k s ∧ StageCarried Cn T T' k s ∧ X s ∧ G s) →
      T'.pl.manStart (k + 1) ≤ t₁ → (T'.pl.P (k + 1)).aPrev = T'.pl.frakAman k)
    (hch : ∀ ts ∈ Icc (T.pl.t k) t₁,
      (T'.pl.manStart (k + 1) ≤ ts → (T'.pl.P (k + 1)).aPrev = T'.pl.frakAman k) →
      (T'.pl.manStart (k + 1) ≤ ts →
        (ts - T'.pl.manStart (k + 1)) * (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k) ≤ 3.8) →
      (∀ sv : ℝ, Evolution.Tower.Crossed T'.pl k sv → T'.pl.slow k ts ≤ sv + c.D + 1 / 20) →
      (∀ s ∈ Ico (T.pl.t k) ts, StageCarried Cn T T' k s ∧ G s) →
      StageRecords pde Cr Cε En T T' k ts ∧ StageCarried Cn T T' k ts ∧ X ts ∧ G ts ∧
        (∃ ε > 0, ∀ s ∈ Ico ts (ts + ε), s ≤ t₁ → StageCarried Cn T T' k s ∧ G s)) :
    ∀ s ∈ Icc (T.pl.t k) t₁, StageRecords pde Cr Cε En T T' k s ∧ StageCarried Cn T T' k s ∧
    X s ∧ G s := by
  have hlt : T.pl.t k < T'.pl.manStart (k + 1) := (stageSystemR_window_aux_pr hrun).2.2.2.1
  have hmaxpos :
      0 < (T.pl.steerSched (k + 1) * (κc * Real.exp 0.123 * T.pl.Aflat k) ^ (1 / 6 : ℝ)) :=
    mul_pos hsteer (Real.rpow_pos_of_pos (by positivity) _)
  have hslow_eq : ∀ u, T'.pl.slow k u = T'.pl.varpiS k * (u - T'.pl.manStart (k + 1)) := by
    intro u; unfold Tower.TowerData.slow Tower.TowerData.varpiS; ring
  have hϖnn : 0 ≤ T'.pl.varpiS k :=
    stageSystemR_window_aux_varpiS_nonneg T T' k c β Λ a t₁ hrun hsteer
  set m := T'.pl.manStart (k + 1)
  have hovLow : ∀ ts, ts ≤ m → ∀ sv, Evolution.Tower.Crossed T'.pl k sv →
      T'.pl.slow k ts ≤ sv + c.D + 1 / 20 := by
    intro ts hts sv hcr
    have : T'.pl.slow k ts ≤ 0 := stageSystemR_aux_slow_nonpos hϖnn hts
    linarith [hcr.1, c.pos]
  have low : ∀ s ∈ Icc (T.pl.t k) t₁, s < m → StageRecords pde Cr Cε En T T' k s ∧
      StageCarried Cn T T' k s ∧ X s ∧ G s :=
    stageSystemR_window_aux_regenLow Cr Cε En Cn T T' k β Λ a c hsteer t₁ hrun X G hch
  have haP : m ≤ t₁ → (T'.pl.P (k + 1)).aPrev = T'.pl.frakAman k := fun hm ↦
    ham (fun s hs hst ↦ low s ⟨hs.1, hst⟩ hs.2) hm
  have hclk : ∀ ts ∈ Icc (T.pl.t k) t₁, (∀ s ∈ Ico (T.pl.t k) ts, StageCarried Cn T T' k s ∧ G s) →
      m < ts →
      T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k ≤ Real.exp (5e-7) * T'.pl.varpiS k ∧
        T'.pl.varpiS k ≤
          (T.pl.steerSched (k + 1) * (κc * Real.exp 0.123 * T.pl.Aflat k) ^ (1 / 6 : ℝ)) ∧
          0 < T'.pl.varpiS k := by
    intro ts hts hw hlt'
    set u := (m + ts) / 2 with hu
    have hu1 : m < u := by rw [hu]; linarith
    have hu2 : u < ts := by rw [hu]; linarith
    have hwin := Tower.stepFacts_suppliers_aux_sc_window (hw u ⟨by linarith, hu2⟩).1.1.1 m
        ⟨hlt.le, hu1.le⟩
    obtain ⟨hcl, -, hϖmax, hϖpos⟩ :=
      stageSystemR_landed_aux_clock_alg T T' k c β Λ a t₁ hκ hsteer hAflat hmono hrun
      (haP (hlt'.le.trans hts.2)) hwin
    exact ⟨hcl, hϖmax, hϖpos⟩
  have h2 : ∀ ts ∈ Icc (T.pl.t k) t₁, T'.pl.varpiS k ≤
      (T.pl.steerSched (k + 1) * (κc * Real.exp 0.123 * T.pl.Aflat k) ^ (1 / 6 : ℝ)) →
      T'.pl.varpiS k * (ts - t₀) ≤ 0.05 := by
    intro ts hts hϖmax
    calc T'.pl.varpiS k * (ts - t₀) ≤
          T'.pl.varpiS k * (t₁ - t₀) := mul_le_mul_of_nonneg_left (by linarith [hts.2]) hϖnn
      _ ≤ (T.pl.steerSched (k + 1) * (κc * Real.exp 0.123 * T.pl.Aflat k) ^ (1 / 6 : ℝ)) *
            (0.05 / (T.pl.steerSched (k + 1) *
              (κc * Real.exp 0.123 * T.pl.Aflat k) ^ (1 / 6 : ℝ))) :=
          mul_le_mul hϖmax hcap (sub_nonneg.mpr ht₀) hmaxpos.le
      _ = 0.05 := by rw [mul_div_assoc']; exact mul_div_cancel_left₀ _ hmaxpos.ne'
  have helapsed : ∀ ts ∈ Icc (T.pl.t k) t₁,
      (∀ s ∈ Ico (T.pl.t k) ts, StageCarried Cn T T' k s ∧ G s) →
      m ≤ ts → (ts - m) * (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k) ≤ 3.8 := by
    intro ts hts hw hms
    rcases hms.lt_or_eq with hlt' | heq
    swap
    · rw [heq, sub_self, zero_mul]; norm_num
    obtain ⟨hcl, hϖmax, hϖpos⟩ := hclk ts hts hw hlt'
    have hbud : T'.pl.varpiS k * (ts - m) ≤ 3.75 := by
      have h2' := h2 ts hts hϖmax
      by_cases hm0 : m ≤ t₀
      · have h1 := hslow0 hm0
        have : T'.pl.varpiS k * (ts - m) = T'.pl.varpiS k * (t₀ - m) +
            T'.pl.varpiS k * (ts - t₀) := by ring
        linarith
      · push Not at hm0
        have h3 : T'.pl.varpiS k * (ts - m) ≤ T'.pl.varpiS k * (ts - t₀) :=
          mul_le_mul_of_nonneg_left (by linarith) hϖpos.le
        linarith
    calc (ts - m) * (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k)
        ≤ (ts - m) * (Real.exp (5e-7) * T'.pl.varpiS k) :=
          mul_le_mul_of_nonneg_left hcl (by linarith)
      _ = Real.exp (5e-7) * (T'.pl.varpiS k * (ts - m)) := by ring
      _ ≤ Real.exp (5e-7) * 3.75 := mul_le_mul_of_nonneg_left hbud (Real.exp_pos _).le
      _ ≤ 3.8 := Tower.stageSystem_extend_aux_exp_small
  have hov : ∀ ts ∈ Icc (T.pl.t k) t₁, (∀ s ∈ Ico (T.pl.t k) ts, StageCarried Cn T T' k s ∧ G s) →
      ∀ sv, Evolution.Tower.Crossed T'.pl k sv → T'.pl.slow k ts ≤ sv + c.D + 1 / 20 := by
    intro ts hts hw sv hcross
    by_cases hms : ts ≤ m
    · exact hovLow ts hms sv hcross
    · obtain ⟨-, hϖmax, -⟩ := hclk ts hts hw (lt_of_not_ge hms)
      have hincr := h2 ts hts hϖmax
      have hbase := hnl0 sv hcross
      calc T'.pl.slow k ts = T'.pl.slow k t₀ + T'.pl.varpiS k * (ts - t₀) := by
            simp only [hslow_eq]
            ring
        _ ≤ (sv + c.D) + 0.05 := add_le_add hbase hincr
        _ = _ := by norm_num
  have ch := fun ts (hts : ts ∈ Icc (T.pl.t k) t₁) (hw : ∀ s ∈ Ico (T.pl.t k) ts,
      StageCarried Cn T T' k s ∧ G s) ↦
    hch ts hts (fun hms ↦ haP (hms.trans hts.2)) (helapsed ts hts hw) (hov ts hts hw) hw
  have key := Tower.theoremH_bootstrap_aux_induction (T.pl.t k) t₁ (fun s ↦
      StageCarried Cn T T' k s ∧ G s)
    (fun t ht hw ↦ ⟨(ch t ht hw).2.1, (ch t ht hw).2.2.2.1⟩)
    (fun t ht hw ↦ (ch t ⟨ht.1, ht.2.le⟩ (fun s hs ↦ hw s ⟨hs.1, hs.2.le⟩)).2.2.2.2)
  intro s hs
  have h := ch s hs (fun u hu ↦ key u ⟨hu.1, hu.2.le.trans hs.2⟩)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- Runs of the ring stage system land: there is a regular partial run `T₁` up to some `t₁` with the
stage records and carried bounds on `[t_k, t₁]`, a crossing at slow time `sv` with landing time
`ofSlow(sv + D)` inside `(t_k, t₁)`, positive slow rate, the window amplitude as units, and
`t₁ ≤ t_k + 1.09/σ_{k-1} + 3.75 / (steerSched (κ_c e^(-10⁻⁶) A_flat)^(1/6))`. -/
theorem stageSystemR_landed
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (pn : LayerParams)
    (hINIT : ∃ T₀ : TowerData g κc Pr, T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T₀ k
      c pn.β pn.Λ pn.aPrev (T.pl.t k) ∧
      T₀.BaseOKRing Cn b ∧ T₀.RunRegular k (T.pl.t k) ∧ T₀.pl.manStart (k + 1) = T.pl.t k + 1)
    (Γ : Evolution.StepConsts k)
    (hSF : ∀ (T' : TowerData g κc Pr) (t₀ : ℝ), T.pl.t k ≤ t₀ →
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev t₀ →
      T'.BaseOKRing Cn b → T'.RunRegular k t₀ →
      (∀ v ∈ Icc 0 t₀, |deriv T'.pl.ψ v| ≤ 1) →
      (∀ s ∈ Icc (T.pl.t k) t₀, StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k
        s ∧ StageCarried Cn T T' k s) →
      (T.pl.t k < t₀ → ∀ t ∈ Icc (T.pl.t k) t₀, |(T'.nbg (k + 1) t₀).kappaC t| ≤ 2 * κc) →
      Evolution.NotLandedBefore T' k c t₀ →
      Evolution.StepFacts K χ₀ hχ T T' b k pn c t₀ Γ ∧
      Evolution.SolvesStagePre K χ₀ hχ T T' b k pn c t₀ Γ ∧
      Evolution.SolvesStagePost K χ₀ hχ T T' b k pn c t₀ Γ)
    (hPSI1 : ∀ (T' : TowerData g κc Pr) (t : ℝ),
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev t →
      T'.BaseOKRing Cn b → T'.RunRegular k t →
      t ≤ T.pl.t k + (1.09 / T.pl.sigmaFlat (k - 1) +
        3.75 / (T.pl.steerSched (k + 1) *
          (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ))) →
      (∀ s ∈ Icc (T.pl.t k) t, StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k
        s ∧ StageCarried Cn T T' k s) →
      ∀ v ∈ Icc 0 t, |deriv T'.pl.ψ v| ≤ 1)
    (δ : ℝ) (hδ : 0 < δ)
    (hSTEP : ∀ (T' : TowerData g κc Pr) (t₀ ηs : ℝ), 0 < ηs → ηs ≤ δ → T.pl.t k ≤ t₀ →
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev t₀ →
      T'.BaseOKRing Cn b → T'.RunRegular k t₀ →
      (∀ j, k + 2 ≤ j → ∀ t, T.pl.t k < t → t ≤ t₀ → T'.node j t = T'.xc t) →
      (t₀ < T'.pl.manStart (k + 1) → t₀ + ηs ≤ T'.pl.manStart (k + 1)) →
      Evolution.StepFacts K χ₀ hχ T T' b k pn c t₀ Γ →
      Evolution.SolvesStagePre K χ₀ hχ T T' b k pn c t₀ Γ →
      Evolution.SolvesStagePost K χ₀ hχ T T' b k pn c t₀ Γ →
      ∃ (T'' : TowerData g κc Pr) (δ' : ℝ), 0 < δ' ∧ δ' ≤ ηs ∧
        T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T'' k c pn.β pn.Λ pn.aPrev
          (t₀ + δ') ∧ T''.BaseOKRing Cn b ∧
        T''.RunRegular k (t₀ + δ') ∧
        (∀ j, k + 2 ≤ j → ∀ t, T.pl.t k < t → t ≤ t₀ + δ' → T''.node j t = T''.xc t) ∧
        (t₀ + δ' < T''.pl.manStart (k + 1) → t₀ + δ' + 1 ≤ T''.pl.manStart (k + 1)) ∧
        Evolution.RunsAgreeUpTo T'' T' k t₀ ∧ (δ' = ηs ∨ Evolution.SwitchAt T'' k c (t₀ + δ')))
    (hCH : ∀ (T' : TowerData g κc Pr) (t₁ : ℝ),
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev t₁ →
      T'.BaseOKRing Cn b → T'.RunRegular k t₁ →
      t₁ ≤ T.pl.t k + (1.09 / T.pl.sigmaFlat (k - 1) +
        3.75 / (T.pl.steerSched (k + 1) *
          (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ))) →
      ∀ ts ∈ Icc (T.pl.t k) t₁, (T'.pl.manStart (k + 1) ≤ ts → pn.aPrev = T'.pl.frakAman k) →
      (T'.pl.manStart (k + 1) ≤ ts →
        (ts - T'.pl.manStart (k + 1)) * (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k) ≤ 3.8) →
      (∀ sv : ℝ, Evolution.Tower.Crossed T'.pl k sv → T'.pl.slow k ts ≤ sv + c.D + 1 / 20) →
      (∀ s ∈ Ico (T.pl.t k) ts, StageCarried Cn T T' k s ∧ GwClause T T' k pn.Λ s) →
      StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k ts ∧
      StageCarried Cn T T' k ts ∧
        T'.LnodeGrow Cd (k + 1) (T'.pl.tIn (k + 1)) ts ∧
        TowerEstimates.TowerData.ClassFacts T'.pl k ts ∧
        (∃ (Cring : ℕ → ℝ) (εring : ℝ), RInputsRing (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T T' b
          Kc k c pn.β pn.Λ pn.aPrev ts Cn Cε Cring εring ∧
          ∀ m, 1 ≤ m → m ≤ k → 0 < Cring m ∧ 2 * Cring m ≤ (T'.pl.P m).gauge (Cn (T'.pl.P m).β)) ∧
        StageExitRing T k T' ts ∧
        (∀ m, 1 ≤ m → m ≤ k → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cn m ts) ∧
        (T'.pl.manStart (k + 1) ≤ ts → DressedManoeuvreRing T' k ts t₁) ∧
        (T'.pl.manStart (k + 1) ≤ ts →
          ∀ s' ∈ Icc 0 (T'.pl.slow k ts), |T'.pl.realEps1 k s'| ≤ 0.0015 ∧ |T'.pl.realEps2 k s'| ≤
            0.0015 ∧ |T'.pl.realEps3 k s'| ≤ 0.0015 ∧ |T'.pl.realLam k s'| ≤ 3.2e-4 ∧
            |T'.pl.realEta k s'| ≤ 1e-10) ∧
        (T.pl.t k < ts → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cn k ts) ∧
        (T'.pl.manStart (k + 1) ≤ ts → ∀ u ∈ Icc (T'.pl.manStart (k + 1)) ts,
          0 < T'.pl.growth (k + 1) u ∧ (1 - 0.47) * T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ≤
            T'.pl.growth (k + 1) u) ∧
        (∀ u ∈ Icc (T.pl.t k) ts, T'.pl.growth (k + 1) u ≤ Real.exp (1 / 2) * Real.exp pn.Λ) ∧
          StageWindowRing T k T' ts ∧
          (T.pl.t k < ts → ∀ t ∈ Icc (T.pl.t k) ts,
            |(T'.nbg (k + 1) ts).kappaC t / (κc * T'.conjFactor (k + 1) t) - 1| ≤ 1e-6 ∧
            |(T'.nbg (k + 1) ts).kappaC t| ≤ 2 * κc) ∧
        GwClause T T' k pn.Λ ts ∧
        (∃ ε > 0, ∀ s ∈ Ico ts (ts + ε), s ≤ t₁ → StageCarried Cn T T' k s ∧
          GwClause T T' k pn.Λ s))
    (haman : ∀ (T' : TowerData g κc Pr) (t₁ : ℝ),
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev t₁ →
      T'.BaseOKRing Cn b → T'.RunRegular k t₁ →
      (∀ s ∈ Ico (T.pl.t k) (T'.pl.manStart (k + 1)), s ≤ t₁ →
        StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k s ∧
        StageCarried Cn T T' k s ∧
        (T.pl.t k < s → ∀ t ∈ Icc (T.pl.t k) s, |(T'.nbg (k + 1) s).kappaC t| ≤ 2 * κc)) →
      T'.pl.manStart (k + 1) ≤ t₁ → pn.aPrev = T'.pl.frakAman k)
    :
    ∃ (T₁ : TowerData g κc Pr) (t₁ sv : ℝ),
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T₁ k c pn.β pn.Λ pn.aPrev t₁ ∧
      T₁.BaseOKRing Cn b ∧
      T₁.RunRegular k t₁ ∧ (∀ j, k + 2 ≤ j → ∀ t, T.pl.t k < t → t ≤ t₁ → T₁.node j t = T₁.xc t) ∧
      (∀ s ∈ Icc (T.pl.t k) t₁, StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T₁ k
        s ∧ StageCarried Cn T T₁ k s) ∧
      Evolution.Tower.Crossed T₁.pl k sv ∧ T.pl.t k < T₁.pl.ofSlow k (sv + c.D) ∧
      T₁.pl.ofSlow k (sv + c.D) < t₁ ∧
      0 < T₁.pl.varpiS k ∧ pn.aPrev = T₁.pl.frakAman k ∧
      (∃ t₀ ∈ Icc (T.pl.t k) (T₁.pl.ofSlow k (sv + c.D)),
        t₁ - t₀ ≤
          0.05 / (T.pl.steerSched (k + 1) * (κc * Real.exp 0.123 * T.pl.Aflat k) ^ (1 / 6 : ℝ)) ∧
        (T₁.pl.manStart (k + 1) ≤ t₀ → T₁.pl.varpiS k * (t₀ - T₁.pl.manStart (k + 1)) ≤ 3.7) ∧
        (∀ sv', Evolution.Tower.Crossed T₁.pl k sv' → T₁.pl.slow k t₀ ≤ sv' + c.D)) ∧
      t₁ ≤ T.pl.t k + (1.09 / T.pl.sigmaFlat (k - 1) +
        3.75 / (T.pl.steerSched (k + 1) *
          (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ))) := by
  have hk : 1 ≤ k := hD.hk
  have hκ : 0 < κc := hD.kpos
  have hSR := hD.state.1
  have hmono : T.pl.t (k - 1) ≤ T.pl.t k :=
    hSR.t_mono.monotoneOn (by simp) (by simp) (Nat.sub_le k 1)
  have hAflat : 0 < T.pl.Aflat k := hSR.Aflat_pos k le_rfl
  have hsteer : 0 < T.pl.steerSched (k + 1) :=
    sfR_book_aux_steerSched_pos hSR hκ (k + 1) (by omega) le_rfl
  have hDpos : 0 < c.D := c.pos
  set ϖmax := T.pl.steerSched (k + 1) * (κc * Real.exp 0.123 * T.pl.Aflat k) ^ (1 / 6 : ℝ)
  set ϖmin := T.pl.steerSched (k + 1) * (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^
      (1 / 6 : ℝ) with hϖmin_def
  obtain ⟨hmaxpos, hminpos, hminmax⟩ : 0 < ϖmax ∧ 0 < ϖmin ∧ ϖmin ≤ ϖmax :=
    stageSystemR_aux_steerRates hκ hAflat hsteer
  have hcapcmp : 0.05 / ϖmax ≤ 0.05 / ϖmin :=
    div_le_div_of_nonneg_left (by norm_num) hminpos hminmax
  set H := 1.09 / T.pl.sigmaFlat (k - 1) + 3.7 / ϖmin with hH_def
  set Hf := 1.09 / T.pl.sigmaFlat (k - 1) + 3.75 / ϖmin with hHf_def
  have hHnn : 0 ≤ Hf := by
    have h1 : 0 ≤ 1.09 / T.pl.sigmaFlat (k - 1) := div_nonneg (by norm_num) (Real.sqrt_nonneg _)
    have h2 : 0 ≤ 3.75 / ϖmin := div_nonneg (by norm_num) hminpos.le
    linarith
  set ηs := min (min δ (0.05 / ϖmax)) 1
  have hηpos : 0 < ηs := lt_min (lt_min hδ (div_pos (by norm_num) hmaxpos)) one_pos
  have hηδ : ηs ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hη1 : ηs ≤ 1 := min_le_right _ _
  have hηcap : ηs ≤ 0.05 / ϖmax := (min_le_left _ _).trans (min_le_right _ _)
  have hdich : ∀ (T' : TowerData g κc Pr) (t : ℝ), T.pl.t k ≤ t →
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev t →
      (∀ s ∈ Ico (T.pl.t k) t, StageRecords
        (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k s) →
        Evolution.StepFacts K χ₀ hχ T T' b k pn c t Γ →
      ∀ t' ∈ Ico (T'.pl.manStart (k + 1)) t, 0 < T'.pl.varpiS k →
      (∀ s' ∈ Icc 0 (T'.pl.slow k t'),
          overTilt (T'.pl.psi0 (k + 1)) (flatControl s') (T'.pl.childC k (T'.pl.ofSlow k s')) < 1) ∨
        (∃ sv, Evolution.Tower.Crossed T'.pl k sv ∧ T'.pl.ofSlow k sv ≤ t') := by
    intro T' t _ hrun hrec hF t' ht' hϖ
    have hψ : 0 < T'.pl.psi0 (k + 1) := lt_of_lt_of_le hF.boxOK.psi hF.psi_box.1
    have hψ' : T'.pl.psi0 (k + 1) < Real.pi / 2 := by
      have h1 := hF.psi_box.2; have h2 := hF.boxOK.psiHi; have h3 := Real.pi_gt_three; linarith
    exact Evolution.cross_dichotomy K hK χ₀ hχ η T T' b k hk pn c t hrun hmono hψ hψ' hϖ t'
        ⟨ht'.1, ht'.2.le⟩
      (fun t'' ht'' ↦
        (Tower.stepFacts_suppliers_aux_sd_level
          (hrec t'' ⟨ht''.1, lt_of_le_of_lt ht''.2 ht'.2⟩).2.1).ne')
  obtain ⟨T₀, hrun₀, hB₀, hreg₀, hms₀⟩ := hINIT
  have hslow_eq : ∀ (T' : TowerData g κc Pr) u, T'.pl.slow k u =
      T'.pl.varpiS k * (u - T'.pl.manStart (k + 1)) := by
    intro T' u; unfold Tower.TowerData.slow Tower.TowerData.varpiS; ring
  have hslow_tk : ∀ sv, Evolution.Tower.Crossed T₀.pl k sv →
      T₀.pl.slow k (T.pl.t k) ≤ sv + c.D := by
    intro sv hsv
    have hϖ0 : 0 ≤ T₀.pl.varpiS k :=
      stageSystemR_window_aux_varpiS_nonneg T T₀ k c _ _ _ _ hrun₀ hsteer
    have : T₀.pl.slow k (T.pl.t k) ≤ 0 :=
      stageSystemR_aux_slow_nonpos hϖ0 (stageSystemR_window_aux_pr hrun₀).2.2.2.1.le
    linarith [hsv.1]
  have hrc₀ : StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T₀ k (T.pl.t k) ∧
      StageCarried Cn T T₀ k (T.pl.t k) := by
    have h := hCH T₀ (T.pl.t k) hrun₀ hB₀ hreg₀ (by linarith) (T.pl.t k) ⟨le_rfl, le_rfl⟩
      (fun h ↦ absurd h (not_le.mpr (stageSystemR_window_aux_pr hrun₀).2.2.2.1))
      (fun h ↦ absurd h (not_le.mpr (stageSystemR_window_aux_pr hrun₀).2.2.2.1))
      (fun sv hsv ↦ by linarith [hslow_tk sv hsv]) (fun u hu ↦ absurd hu.2 (not_lt.mpr hu.1))
    exact ⟨h.1, h.2.1⟩
  let good : TowerData g κc Pr × ℝ → Prop := fun p ↦ T.pl.t k ≤ p.2 ∧
    T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K p.1 k c pn.β pn.Λ pn.aPrev p.2 ∧
      p.1.BaseOKRing Cn b ∧ p.1.RunRegular k p.2 ∧
    (∀ j, k + 2 ≤ j → ∀ t, T.pl.t k < t → t ≤ p.2 → p.1.node j t = p.1.xc t) ∧
    (p.2 < p.1.pl.manStart (k + 1) → p.2 + 1 ≤ p.1.pl.manStart (k + 1)) ∧
    (∀ s ∈ Icc (T.pl.t k) p.2, StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T p.1 k
      s ∧ StageCarried Cn T p.1 k s) ∧
    (∀ s ∈ Icc (T.pl.t k) p.2, T.pl.t k < s → ∀ t ∈ Icc (T.pl.t k) s,
      |(p.1.nbg (k + 1) s).kappaC t| ≤ 2 * κc) ∧
    p.2 ≤ T.pl.t k + Hf ∧
    ∃ t₀ ∈ Icc (T.pl.t k) p.2, p.2 - t₀ ≤ 0.05 / ϖmax ∧
      (p.1.pl.manStart (k + 1) ≤ t₀ → p.1.pl.varpiS k * (t₀ - p.1.pl.manStart (k + 1)) ≤ 3.7) ∧
      (∀ sv, Evolution.Tower.Crossed p.1.pl k sv → p.1.pl.slow k t₀ ≤ sv + c.D)
  let landed : TowerData g κc Pr × ℝ → Prop := fun p ↦ ∃ sv, Evolution.Tower.Crossed p.1.pl k sv ∧
      p.1.pl.ofSlow k (sv + c.D) < p.2
  have hNL : ∀ p, ¬ landed p → Evolution.NotLandedBefore p.1 k c p.2 :=
    fun p hnl sv hsv ↦ not_lt.mp fun h ↦ hnl ⟨sv, hsv, h⟩
  obtain ⟨⟨T₁, t₁⟩, ⟨_, hrun₁, hB₁, hreg₁, hfree₁, -, hrec₁, hkap₁, hlen₁, t₀,
      ht₀, hcap₁, hslow₁, hnl₁⟩, ⟨sv, hsv, hl⟩⟩ :=
    Tower.stageSystem_extend_aux_iterate good landed (fun p ↦ p.2)
      (fun p ↦ ((@ite ℕ (p.1.pl.manStart (k + 1) ≤ p.2) (Classical.dec _) 1 0) +
        (@ite ℕ (∃ sv, Evolution.Tower.Crossed p.1.pl k sv ∧ p.1.pl.ofSlow k sv ≤ p.2)
          (Classical.dec _) 1 0) +
        (@ite ℕ (∃ sv, Evolution.Tower.Crossed p.1.pl k sv ∧ p.1.pl.ofSlow k (sv + c.D) ≤ p.2)
          (Classical.dec _) 1 0)))
      ηs H (T.pl.t k) hηpos
      (fun p _ ↦ Tower.stageSystem_extend_aux_evCount_le p.1.pl k c p.2)
      (fun p hg hnl ↦ by
        obtain ⟨hkt, hrun, hB, hreg, -, -, hrec, hkap, hlen, -⟩ := hg
        have hF :=
          (hSF p.1 p.2 hkt hrun hB hreg
              (hPSI1 p.1 p.2 hrun hB hreg (by rw [hHf_def] at hlen; exact hlen) hrec) hrec
          (hkap p.2 ⟨hkt, le_rfl⟩) (hNL p hnl)).1
        have hapr :=
          (stageSystemR_landed_aux_apriori Cr Cε En T p.1 k pn.β pn.Λ pn.aPrev hk hmono hκ c p.2
              hsteer hAflat hkt hrun
          (fun s hs ↦ (hrec s ⟨hs.1, hs.2.le⟩).1) (hNL p hnl)
          (fun hms ↦ ((stageSystemR_window_aux_pr hrun).2.2.2.2).trans
            (haman p.1 p.2 hrun hB hreg (fun s hs _ ↦
              ⟨(hrec s ⟨hs.1, (lt_of_lt_of_le hs.2 hms).le⟩).1,
              (hrec s ⟨hs.1, (lt_of_lt_of_le hs.2 hms).le⟩).2,
                hkap s ⟨hs.1, (lt_of_lt_of_le hs.2 hms).le⟩⟩) hms))
          (hdich p.1 p.2 hkt hrun (fun s hs ↦ (hrec s ⟨hs.1, hs.2.le⟩).1) hF)).1
        rw [← hϖmin_def] at hapr; rw [hH_def]; linarith)
      (fun p hg hnl ↦ by
        obtain ⟨hkt, hrun, hB, hreg, hfree, hmar, hrec, hkap, hlen, -⟩ := hg
        have hnl' := hNL p hnl
        obtain ⟨hF, hPre, hPost⟩ :=
          hSF p.1 p.2 hkt hrun hB hreg
              (hPSI1 p.1 p.2 hrun hB hreg (by rw [hHf_def] at hlen; exact hlen) hrec) hrec
          (hkap p.2 ⟨hkt, le_rfl⟩) hnl'
        have hrecO : ∀ s ∈ Ico (T.pl.t k) p.2,
            StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T p.1 k s :=
          fun s hs ↦ (hrec s ⟨hs.1, hs.2.le⟩).1
        have haPp : p.1.pl.manStart (k + 1) ≤ p.2 → (p.1.pl.P (k + 1)).aPrev = p.1.pl.frakAman k :=
          fun hms ↦
          ((stageSystemR_window_aux_pr hrun).2.2.2.2).trans
            (haman p.1 p.2 hrun hB hreg (fun s hs _ ↦
              ⟨(hrec s ⟨hs.1, (lt_of_lt_of_le hs.2 hms).le⟩).1,
              (hrec s ⟨hs.1, (lt_of_lt_of_le hs.2 hms).le⟩).2,
                hkap s ⟨hs.1, (lt_of_lt_of_le hs.2 hms).le⟩⟩) hms)
        obtain ⟨haprT, haprS⟩ := stageSystemR_landed_aux_apriori Cr Cε En T p.1 k pn.β pn.Λ pn.aPrev
            hk hmono hκ c p.2 hsteer hAflat
          hkt hrun hrecO hnl' haPp (hdich p.1 p.2 hkt hrun hrecO hF)
        obtain ⟨T'', δ', hδ'0, hδ'η, hrun'', hB'', hreg'', hfree'', hmar'', hag, hsw⟩ :=
          hSTEP p.1 p.2 ηs hηpos hηδ hkt hrun hB hreg hfree (fun hlt ↦ by
            linarith [hmar hlt, hη1]) hF hPre hPost
        have hagP : Tower.RunsAgreeUpTo T''.pl p.1.pl k p.2 := hag.1
        have hcap : p.2 + δ' - p.2 ≤ 0.05 / ϖmax := by linarith
        have hlen'' : p.2 + δ' ≤ T.pl.t k + (1.09 / T.pl.sigmaFlat (k - 1) + 3.75 / ϖmin) := by
          rw [← hϖmin_def] at haprT
          have hδcap : δ' ≤ 0.05 / ϖmin := hδ'η.trans (hηcap.trans hcapcmp)
          calc p.2 + δ' ≤
                (T.pl.t k + 1.09 / T.pl.sigmaFlat (k - 1) + 3.7 / ϖmin) + 0.05 / ϖmin :=
                add_le_add haprT hδcap
            _ = _ := by ring
        have hslow0 : T''.pl.manStart (k + 1) ≤ p.2 →
              T''.pl.varpiS k * (p.2 - T''.pl.manStart (k + 1)) ≤ 3.7 := by
          intro hms''
          obtain ⟨hms_eq, -, hϖ_eq, -⟩ :=
            stageSystemR_landed_aux_persist_clock T p.1 T'' k c pn.β pn.Λ pn.aPrev
                p.2 (p.2 + δ') p.2
            hmono hrun hrun'' hagP (Or.inr hms'')
          rw [hms_eq, hϖ_eq]; exact haprS (hms_eq ▸ hms'')
        have hnl0'' : ∀ sv, Evolution.Tower.Crossed T''.pl k sv → T''.pl.slow k p.2 ≤ sv + c.D :=
          stageSystemR_landed_aux_nl_transfer T p.1 T'' k c pn.β pn.Λ pn.aPrev p.2 (p.2 + δ') p.2
              hmono hrun hrun''
            hagP (stageSystemR_window_aux_varpiS_nonneg T T'' k c _ _ _ _ hrun'' hsteer) hnl'
        have hrec'' := stageSystemR_landed_aux_regen Cr Cε En Cn T T'' k pn.β pn.Λ pn.aPrev c hκ
              hmono hsteer hAflat p.2 (p.2 + δ')
          (by linarith) hrun'' hcap hslow0 hnl0''
          (fun ts ↦ T''.LnodeGrow Cd (k + 1) (T''.pl.tIn (k + 1)) ts ∧
            TowerEstimates.TowerData.ClassFacts T''.pl k ts ∧
            (∃ (Cring : ℕ → ℝ) (εring : ℝ),
              RInputsRing (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T T'' b Kc k c pn.β pn.Λ
              pn.aPrev ts Cn Cε Cring εring ∧
              ∀ m, 1 ≤ m → m ≤ k → 0 < Cring m ∧
              2 * Cring m ≤ (T''.pl.P m).gauge (Cn (T''.pl.P m).β)) ∧
            StageExitRing T k T'' ts ∧
            (∀ m, 1 ≤ m → m ≤ k → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T'' Cn m ts) ∧
            (T''.pl.manStart (k + 1) ≤ ts → DressedManoeuvreRing T'' k ts (p.2 + δ')) ∧
            (T''.pl.manStart (k + 1) ≤ ts →
              ∀ s' ∈ Icc 0 (T''.pl.slow k ts), |T''.pl.realEps1 k s'| ≤ 0.0015 ∧
              |T''.pl.realEps2 k s'| ≤ 0.0015 ∧ |T''.pl.realEps3 k s'| ≤ 0.0015 ∧
              |T''.pl.realLam k s'| ≤ 3.2e-4 ∧ |T''.pl.realEta k s'| ≤ 1e-10) ∧
            (T.pl.t k < ts → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T'' Cn k ts) ∧
            (T''.pl.manStart (k + 1) ≤ ts → ∀ u ∈ Icc (T''.pl.manStart (k + 1)) ts,
              0 < T''.pl.growth (k + 1) u ∧
              (1 - 0.47) * T''.pl.growth (k + 1) (T''.pl.manStart (k + 1)) ≤
              T''.pl.growth (k + 1) u) ∧
            (∀ u ∈ Icc (T.pl.t k) ts, T''.pl.growth (k + 1) u ≤ Real.exp (1 / 2) * Real.exp pn.Λ) ∧
            StageWindowRing T k T'' ts ∧
            (T.pl.t k < ts → ∀ t ∈ Icc (T.pl.t k) ts,
              |(T''.nbg (k + 1) ts).kappaC t / (κc * T''.conjFactor (k + 1) t) - 1| ≤ 1e-6 ∧
              |(T''.nbg (k + 1) ts).kappaC t| ≤ 2 * κc)) (fun ts ↦ GwClause T T'' k pn.Λ ts)
          (fun hw hms ↦ ((stageSystemR_window_aux_pr hrun'').2.2.2.2).trans
              (haman T'' (p.2 + δ') hrun'' hB'' hreg''
            (fun s hs hle ↦ ⟨(hw s hs hle).1, (hw s hs hle).2.1, fun htk t ht ↦
              ((hw s hs hle).2.2.1.2.2.2.2.2.2.2.2.2.2.2 htk t ht).2⟩) hms))
          (fun ts hts ham hel hov hw ↦
              ((fun h5 ↦
                ⟨h5.1, h5.2.1, ⟨h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2.1, h5.2.2.2.2.2.1,
                  h5.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.2.1,
                  h5.2.2.2.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.2.2.2.2.1,
                  h5.2.2.2.2.2.2.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
              h5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩)
              (hCH T'' (p.2 + δ') hrun'' hB'' hreg'' hlen'' ts hts
            (fun hms ↦ ((stageSystemR_window_aux_pr hrun'').2.2.2.2).symm.trans (ham hms)) hel
              hov hw)))
        have E := stageSystemR_landed_aux_evCount_step T p.1 T'' k c pn.β pn.Λ pn.aPrev p.2
              (p.2 + δ') p.2 (p.2 + δ') hmono
          hrun hrun'' hagP (stageSystemR_window_aux_varpiS_nonneg T p.1 k c _ _ _ _ hrun hsteer)
          (by linarith)
        refine ⟨⟨T'', p.2 + δ'⟩, ⟨by linarith, hrun'', hB'', hreg'', hfree'', hmar'', fun s hs ↦
              ⟨(hrec'' s hs).1, (hrec'' s hs).2.1⟩,
          fun s hs htk t ht ↦ ((hrec'' s hs).2.2.1.2.2.2.2.2.2.2.2.2.2.2 htk t ht).2,
              by rw [← hHf_def] at hlen''; exact hlen'',
          p.2, ⟨hkt, by linarith⟩, by linarith, hslow0, hnl0''⟩, E.1, ?_⟩
        rcases hsw with h | h
        · left; change p.2 + δ' = p.2 + ηs; rw [h]
        · right; exact ⟨show p.2 < p.2 + δ' by linarith, E.2 (by linarith) h⟩)
      ⟨T₀, T.pl.t k⟩
      ⟨le_rfl, hrun₀, hB₀, hreg₀, fun j _ t ht1 ht2 ↦ absurd ht2 (not_le.mpr ht1), fun _ ↦ by
        rw [hms₀], fun s hs ↦ by
          obtain rfl : s = T.pl.t k := le_antisymm hs.2 hs.1
          exact hrc₀,
        fun s hs htk ↦ absurd htk (not_lt.mpr hs.2),
        by linarith, T.pl.t k, ⟨le_rfl, le_rfl⟩,
              by linarith [div_nonneg (show (0 : ℝ) ≤ 0.05 by norm_num) hmaxpos.le],
        fun h ↦ absurd h (not_le.mpr (stageSystemR_window_aux_pr hrun₀).2.2.2.1), hslow_tk⟩
      le_rfl
  have hlt₁ : T.pl.t k < T₁.pl.manStart (k + 1) := (stageSystemR_window_aux_pr hrun₁).2.2.2.1
  have hϖnn : 0 ≤ T₁.pl.varpiS k :=
    stageSystemR_window_aux_varpiS_nonneg T T₁ k c _ _ _ _ hrun₁ hsteer
  have hofS_ge : ∀ s, 0 ≤ s → T₁.pl.manStart (k + 1) ≤ T₁.pl.ofSlow k s := by
    intro s hs; unfold Tower.TowerData.ofSlow; have := div_nonneg hs hϖnn; linarith
  have htD_gt : T.pl.t k < T₁.pl.ofSlow k (sv + c.D) :=
    lt_of_lt_of_le hlt₁ (hofS_ge _ (by linarith [hsv.1]))
  have hms₁ : T₁.pl.manStart (k + 1) ≤ t₁ := ((hofS_ge _ (by linarith [hsv.1])).trans hl.le)
  have haP₁ : pn.aPrev = T₁.pl.frakAman k :=
    haman T₁ t₁ hrun₁ hB₁ hreg₁ (fun s hs _ ↦ ⟨(hrec₁ s ⟨hs.1, (lt_of_lt_of_le hs.2 hms₁).le⟩).1,
      (hrec₁ s ⟨hs.1, (lt_of_lt_of_le hs.2 hms₁).le⟩).2,
        hkap₁ s ⟨hs.1, (lt_of_lt_of_le hs.2 hms₁).le⟩⟩) hms₁
  have hϖpos : 0 < T₁.pl.varpiS k := by
    have hwin :=
      Tower.stepFacts_suppliers_aux_sc_window (hrec₁ (T₁.pl.manStart (k + 1)) ⟨hlt₁.le, hms₁⟩).1.1
      (T₁.pl.manStart (k + 1)) ⟨hlt₁.le, le_rfl⟩
    exact (stageSystemR_landed_aux_clock_alg T T₁ k c pn.β pn.Λ pn.aPrev t₁ hκ hsteer
        hAflat hmono hrun₁
      (((stageSystemR_window_aux_pr hrun₁).2.2.2.2).trans haP₁) hwin).2.2.2
  have ht₀D : t₀ ≤ T₁.pl.ofSlow k (sv + c.D) := by
    have h := hnl₁ sv hsv
    rw [hslow_eq] at h
    have h2 : t₀ - T₁.pl.manStart (k + 1) ≤ (sv + c.D) / T₁.pl.varpiS k := by
      rw [le_div_iff₀ hϖpos]; linarith [mul_comm (T₁.pl.varpiS k) (t₀ - T₁.pl.manStart (k + 1))]
    unfold Tower.TowerData.ofSlow; linarith
  refine ⟨T₁, t₁, sv, hrun₁, hB₁, hreg₁, hfree₁, hrec₁, hsv, htD_gt, hl, hϖpos, haP₁,
      ⟨t₀, ⟨ht₀.1, ht₀D⟩, hcap₁, hslow₁, hnl₁⟩, ?_⟩
  rw [hHf_def] at hlen₁; exact hlen₁

/-- Runs of the ring stage system extend past their end: the landed run gives a full stage run `T'`
whose records, carried bounds, dressed manoeuvre, slot bounds of the realized dressing, layer
proposition, growth bounds `(1 - 0.47) growth(manStart) ≤ growth ≤ e^(1/2) e^Λ`, stage window,
buoyancy bound `|κ_C / (κ_c conjFactor) - 1| ≤ 10⁻⁶` and gain clause hold a little past
`t_{k+1}`. -/
theorem stageSystemR_extend
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (pn : LayerParams)
    (hINIT : ∃ T₀ : TowerData g κc Pr, T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T₀ k
      c pn.β pn.Λ pn.aPrev (T.pl.t k) ∧
      T₀.BaseOKRing Cn b ∧ T₀.RunRegular k (T.pl.t k) ∧ T₀.pl.manStart (k + 1) = T.pl.t k + 1)
    (Γ : Evolution.StepConsts k)
    (hSF : ∀ (T' : TowerData g κc Pr) (t₀ : ℝ), T.pl.t k ≤ t₀ →
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev t₀ →
      T'.BaseOKRing Cn b → T'.RunRegular k t₀ →
      (∀ v ∈ Icc 0 t₀, |deriv T'.pl.ψ v| ≤ 1) →
      (∀ s ∈ Icc (T.pl.t k) t₀, StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k
        s ∧ StageCarried Cn T T' k s) →
      (T.pl.t k < t₀ → ∀ t ∈ Icc (T.pl.t k) t₀, |(T'.nbg (k + 1) t₀).kappaC t| ≤ 2 * κc) →
      Evolution.NotLandedBefore T' k c t₀ →
      Evolution.StepFacts K χ₀ hχ T T' b k pn c t₀ Γ ∧
      Evolution.SolvesStagePre K χ₀ hχ T T' b k pn c t₀ Γ ∧
      Evolution.SolvesStagePost K χ₀ hχ T T' b k pn c t₀ Γ)
    (hPSI1 : ∀ (T' : TowerData g κc Pr) (t : ℝ),
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev t →
      T'.BaseOKRing Cn b → T'.RunRegular k t →
      t ≤ T.pl.t k + (1.09 / T.pl.sigmaFlat (k - 1) +
        3.75 / (T.pl.steerSched (k + 1) *
          (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ))) →
      (∀ s ∈ Icc (T.pl.t k) t, StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k
        s ∧ StageCarried Cn T T' k s) →
      ∀ v ∈ Icc 0 t, |deriv T'.pl.ψ v| ≤ 1)
    (δ : ℝ) (hδ : 0 < δ)
    (hSTEP : ∀ (T' : TowerData g κc Pr) (t₀ ηs : ℝ), 0 < ηs → ηs ≤ δ → T.pl.t k ≤ t₀ →
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev t₀ →
      T'.BaseOKRing Cn b → T'.RunRegular k t₀ →
      (∀ j, k + 2 ≤ j → ∀ t, T.pl.t k < t → t ≤ t₀ → T'.node j t = T'.xc t) →
      (t₀ < T'.pl.manStart (k + 1) → t₀ + ηs ≤ T'.pl.manStart (k + 1)) →
      Evolution.StepFacts K χ₀ hχ T T' b k pn c t₀ Γ →
      Evolution.SolvesStagePre K χ₀ hχ T T' b k pn c t₀ Γ →
      Evolution.SolvesStagePost K χ₀ hχ T T' b k pn c t₀ Γ →
      ∃ (T'' : TowerData g κc Pr) (δ' : ℝ), 0 < δ' ∧ δ' ≤ ηs ∧
        T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T'' k c pn.β pn.Λ pn.aPrev
          (t₀ + δ') ∧ T''.BaseOKRing Cn b ∧
        T''.RunRegular k (t₀ + δ') ∧
        (∀ j, k + 2 ≤ j → ∀ t, T.pl.t k < t → t ≤ t₀ + δ' → T''.node j t = T''.xc t) ∧
        (t₀ + δ' < T''.pl.manStart (k + 1) → t₀ + δ' + 1 ≤ T''.pl.manStart (k + 1)) ∧
        Evolution.RunsAgreeUpTo T'' T' k t₀ ∧ (δ' = ηs ∨ Evolution.SwitchAt T'' k c (t₀ + δ')))
    (hCH : ∀ (T' : TowerData g κc Pr) (t₁ : ℝ),
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev t₁ →
      T'.BaseOKRing Cn b → T'.RunRegular k t₁ →
      t₁ ≤ T.pl.t k + (1.09 / T.pl.sigmaFlat (k - 1) +
        3.75 / (T.pl.steerSched (k + 1) *
          (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ))) →
      ∀ ts ∈ Icc (T.pl.t k) t₁, (T'.pl.manStart (k + 1) ≤ ts → pn.aPrev = T'.pl.frakAman k) →
      (T'.pl.manStart (k + 1) ≤ ts →
        (ts - T'.pl.manStart (k + 1)) * (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k) ≤ 3.8) →
      (∀ sv : ℝ, Evolution.Tower.Crossed T'.pl k sv → T'.pl.slow k ts ≤ sv + c.D + 1 / 20) →
      (∀ s ∈ Ico (T.pl.t k) ts, StageCarried Cn T T' k s ∧ GwClause T T' k pn.Λ s) →
      StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k ts ∧
      StageCarried Cn T T' k ts ∧
        T'.LnodeGrow Cd (k + 1) (T'.pl.tIn (k + 1)) ts ∧
        TowerEstimates.TowerData.ClassFacts T'.pl k ts ∧
        (∃ (Cring : ℕ → ℝ) (εring : ℝ), RInputsRing (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T T' b
          Kc k c pn.β pn.Λ pn.aPrev ts Cn Cε Cring εring ∧
          ∀ m, 1 ≤ m → m ≤ k → 0 < Cring m ∧ 2 * Cring m ≤ (T'.pl.P m).gauge (Cn (T'.pl.P m).β)) ∧
        StageExitRing T k T' ts ∧
        (∀ m, 1 ≤ m → m ≤ k → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cn m ts) ∧
        (T'.pl.manStart (k + 1) ≤ ts → DressedManoeuvreRing T' k ts t₁) ∧
        (T'.pl.manStart (k + 1) ≤ ts →
          ∀ s' ∈ Icc 0 (T'.pl.slow k ts), |T'.pl.realEps1 k s'| ≤ 0.0015 ∧ |T'.pl.realEps2 k s'| ≤
            0.0015 ∧ |T'.pl.realEps3 k s'| ≤ 0.0015 ∧ |T'.pl.realLam k s'| ≤ 3.2e-4 ∧
            |T'.pl.realEta k s'| ≤ 1e-10) ∧
        (T.pl.t k < ts → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cn k ts) ∧
        (T'.pl.manStart (k + 1) ≤ ts → ∀ u ∈ Icc (T'.pl.manStart (k + 1)) ts,
          0 < T'.pl.growth (k + 1) u ∧ (1 - 0.47) * T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ≤
            T'.pl.growth (k + 1) u) ∧
        (∀ u ∈ Icc (T.pl.t k) ts, T'.pl.growth (k + 1) u ≤ Real.exp (1 / 2) * Real.exp pn.Λ) ∧
          StageWindowRing T k T' ts ∧
          (T.pl.t k < ts → ∀ t ∈ Icc (T.pl.t k) ts,
            |(T'.nbg (k + 1) ts).kappaC t / (κc * T'.conjFactor (k + 1) t) - 1| ≤ 1e-6 ∧
            |(T'.nbg (k + 1) ts).kappaC t| ≤ 2 * κc) ∧
        GwClause T T' k pn.Λ ts ∧
        (∃ ε > 0, ∀ s ∈ Ico ts (ts + ε), s ≤ t₁ → StageCarried Cn T T' k s ∧
          GwClause T T' k pn.Λ s))
    (haman : ∀ (T' : TowerData g κc Pr) (t₁ : ℝ),
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev t₁ →
      T'.BaseOKRing Cn b → T'.RunRegular k t₁ →
      (∀ s ∈ Ico (T.pl.t k) (T'.pl.manStart (k + 1)), s ≤ t₁ →
        StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k s ∧
        StageCarried Cn T T' k s ∧
        (T.pl.t k < s → ∀ t ∈ Icc (T.pl.t k) s, |(T'.nbg (k + 1) s).kappaC t| ≤ 2 * κc)) →
      T'.pl.manStart (k + 1) ≤ t₁ → pn.aPrev = T'.pl.frakAman k)
    (hGROW : ∀ (T' : TowerData g κc Pr) (t₁ : ℝ),
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev t₁ →
      T'.BaseOKRing Cn b → T'.RunRegular k t₁ →
      T.pl.t k < t₁ →
      t₁ ≤ T.pl.t k + (1.09 / T.pl.sigmaFlat (k - 1) +
        3.75 / (T.pl.steerSched (k + 1) *
          (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ))) →
      (∀ s ∈ Icc (T.pl.t k) t₁, StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k
        s ∧ StageCarried Cn T T' k s) →
      (∃ C : ℝ, 0 < C ∧ 2 * C ≤ (T'.pl.P (k + 1)).gauge (Cr (T'.pl.P (k + 1)).β) ∧
          ∀ s ∈ Icc (T.pl.t k) t₁, T'.pl.H1m (k + 1) C s) ∧
        (∃ CX : ℝ, 0 < CX ∧ CX ≤ (T'.pl.P (k + 1)).gauge (Cr (T'.pl.P (k + 1)).β) ∧
          ∀ s ∈ Icc (T.pl.t k) t₁,
          ∀ R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) s),
            T'.IsKinOnRing (k + 1) s R →
            ∀ t ∈ Icc (T.pl.t k) s, Layer.PhaseRegimeRing g (R.X t) (T'.pl.P (k + 1)).M
              (T'.pl.P (k + 1)).gammaStar CX
              ((T'.pl.P (k + 1)).gammaStar * (T'.pl.P (k + 1)).ell))) :
    ∃ T' : TowerData g κc Pr, T.IsStageRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β
      pn.Λ pn.aPrev ∧ T'.BaseOKRing Cn b ∧
      T'.pl.t (k + 1) ≤ T.pl.t k + (1.09 / T.pl.sigmaFlat (k - 1) +
        3.75 / (T.pl.steerSched (k + 1) *
          (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ))) ∧
      (T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev
        (T'.pl.t (k + 1)) ∧
        T'.RunRegular k (T'.pl.t (k + 1)) ∧
        ContDiffOn ℝ ∞ T'.pl.ψ (Icc (T.pl.t k) (T'.pl.t (k + 1))) ∧
        ContDiffOn ℝ ∞ T'.xc (Icc 0 (T'.pl.t (k + 1))) ∧
        T'.node (k + 2) (T'.pl.t (k + 1)) = T'.xc (T'.pl.t (k + 1)) ∧
        (∃ C : ℝ, 0 < C ∧ 2 * C ≤ (T'.pl.P (k + 1)).gauge (Cr (T'.pl.P (k + 1)).β) ∧
          ∀ s ∈ Icc (T.pl.t k) (T'.pl.t (k + 1)), T'.pl.H1m (k + 1) C s) ∧
        (∀ u ∈ Icc (T.pl.t k) (T'.pl.t (k + 1)),
          T'.pl.growth (k + 1) u * (T'.pl.P (k + 1)).thetaSeed ≤ 32 * (T'.pl.P (k + 1)).thetaPark) ∧
        (∀ u ∈ Icc (T.pl.t k) (T'.pl.t (k + 1)), 0 < T'.pl.growth (k + 1) u) ∧
        (∃ CX : ℝ, 0 < CX ∧ CX ≤ (T'.pl.P (k + 1)).gauge (Cr (T'.pl.P (k + 1)).β) ∧
          ∀ s ∈ Icc (T.pl.t k) (T'.pl.t (k + 1)),
          ∀ R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) s),
            T'.IsKinOnRing (k + 1) s R →
            ∀ t ∈ Icc (T.pl.t k) s, Layer.PhaseRegimeRing g (R.X t) (T'.pl.P (k + 1)).M
              (T'.pl.P (k + 1)).gammaStar CX
              ((T'.pl.P (k + 1)).gammaStar * (T'.pl.P (k + 1)).ell)) ∧
        ∀ s ∈ Icc (T.pl.t k) (T'.pl.t (k + 1)),
          StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k s ∧
          StageCarried Cn T T' k s ∧
          T'.LnodeGrow Cd (k + 1) (T'.pl.tIn (k + 1)) s ∧
                TowerEstimates.TowerData.ClassFacts T'.pl k s ∧
          (∃ (Cring : ℕ → ℝ) (εring : ℝ),
            RInputsRing (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T T' b Kc k c pn.β pn.Λ pn.aPrev s
            Cn Cε Cring εring ∧
            ∀ m, 1 ≤ m → m ≤ k → 0 < Cring m ∧ 2 * Cring m ≤ (T'.pl.P m).gauge (Cn (T'.pl.P m).β)) ∧
          StageExitRing T k T' s ∧
          (∀ m, 1 ≤ m → m ≤ k → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cn m s) ∧
          (T'.pl.manStart (k + 1) ≤ s → DressedManoeuvreRing T' k s (T'.pl.t (k + 1))) ∧
          (T'.pl.manStart (k + 1) ≤ s →
            ∀ s' ∈ Icc 0 (T'.pl.slow k s), |T'.pl.realEps1 k s'| ≤ 0.0015 ∧ |T'.pl.realEps2 k s'| ≤
              0.0015 ∧ |T'.pl.realEps3 k s'| ≤ 0.0015 ∧ |T'.pl.realLam k s'| ≤ 3.2e-4 ∧
              |T'.pl.realEta k s'| ≤ 1e-10) ∧
          (T.pl.t k < s → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cn k s) ∧
          (T'.pl.manStart (k + 1) ≤ s → ∀ u ∈ Icc (T'.pl.manStart (k + 1)) s,
            0 < T'.pl.growth (k + 1) u ∧
            (1 - 0.47) * T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ≤ T'.pl.growth (k + 1) u) ∧
          (∀ u ∈ Icc (T.pl.t k) s, T'.pl.growth (k + 1) u ≤ Real.exp (1 / 2) * Real.exp pn.Λ) ∧
            StageWindowRing T k T' s ∧
            (T.pl.t k < s → ∀ t ∈ Icc (T.pl.t k) s,
              |(T'.nbg (k + 1) s).kappaC t / (κc * T'.conjFactor (k + 1) t) - 1| ≤ 1e-6 ∧
              |(T'.nbg (k + 1) s).kappaC t| ≤ 2 * κc) ∧
          GwClause T T' k pn.Λ s) ∧
      (Tower.TowerData.landingFn Tower.flatScheme k (fun _ ↦ T'.pl) c.D = 0 →
        ∃ ε > 0, T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev
          (T'.pl.t (k + 1) + ε) ∧
        ContDiffOn ℝ ∞ T'.pl.ψ (Icc (T.pl.t k) (T'.pl.t (k + 1) + ε)) ∧
        ContDiffOn ℝ ∞ T'.xc (Icc 0 (T'.pl.t (k + 1) + ε)) ∧
        T'.RunRegular k (T'.pl.t (k + 1) + ε) ∧
        ∀ s ∈ Icc (T.pl.t k) (T'.pl.t (k + 1) + ε),
          StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k s ∧
          StageCarried Cn T T' k s ∧
          T'.LnodeGrow Cd (k + 1) (T'.pl.tIn (k + 1)) s ∧
                  TowerEstimates.TowerData.ClassFacts T'.pl k s ∧
          (∃ (Cring : ℕ → ℝ) (εring : ℝ),
            RInputsRing (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T T' b Kc k c pn.β pn.Λ pn.aPrev s
            Cn Cε Cring εring ∧
            ∀ m, 1 ≤ m → m ≤ k → 0 < Cring m ∧ 2 * Cring m ≤ (T'.pl.P m).gauge (Cn (T'.pl.P m).β)) ∧
          StageExitRing T k T' s ∧
          (∀ m, 1 ≤ m → m ≤ k → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cn m s) ∧
          (T'.pl.manStart (k + 1) ≤ s → DressedManoeuvreRing T' k s (T'.pl.t (k + 1) + ε)) ∧
          (T'.pl.manStart (k + 1) ≤ s →
            ∀ s' ∈ Icc 0 (T'.pl.slow k s), |T'.pl.realEps1 k s'| ≤ 0.0015 ∧ |T'.pl.realEps2 k s'| ≤
              0.0015 ∧ |T'.pl.realEps3 k s'| ≤ 0.0015 ∧ |T'.pl.realLam k s'| ≤ 3.2e-4 ∧
              |T'.pl.realEta k s'| ≤ 1e-10) ∧
          (T.pl.t k < s → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cn k s) ∧
          (T'.pl.manStart (k + 1) ≤ s → ∀ u ∈ Icc (T'.pl.manStart (k + 1)) s,
            0 < T'.pl.growth (k + 1) u ∧
            (1 - 0.47) * T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ≤ T'.pl.growth (k + 1) u) ∧
          (∀ u ∈ Icc (T.pl.t k) s, T'.pl.growth (k + 1) u ≤ Real.exp (1 / 2) * Real.exp pn.Λ) ∧
            StageWindowRing T k T' s ∧
            (T.pl.t k < s → ∀ t ∈ Icc (T.pl.t k) s,
              |(T'.nbg (k + 1) s).kappaC t / (κc * T'.conjFactor (k + 1) t) - 1| ≤ 1e-6 ∧
              |(T'.nbg (k + 1) s).kappaC t| ≤ 2 * κc) ∧
          GwClause T T' k pn.Λ s) := by
  have hk : 1 ≤ k := hD.hk
  have hκ : 0 < κc := hD.kpos
  have hSR := hD.state.1
  have hmonoOn : MonotoneOn T.pl.t {i | i ≤ k} := hSR.t_mono.monotoneOn
  have hmono : T.pl.t (k - 1) ≤ T.pl.t k := hmonoOn (by simp) (by simp) (Nat.sub_le k 1)
  have ht0 : 0 ≤ T.pl.t k := sfR_book_aux_t_nonneg hSR k le_rfl
  have h01 : 0 ≤ T.pl.tIn 1 := by unfold Tower.TowerData.tIn; simp [hSR.t_zero]
  have hAflat : 0 < T.pl.Aflat k := hSR.Aflat_pos k le_rfl
  have hsteer : 0 < T.pl.steerSched (k + 1) :=
    sfR_book_aux_steerSched_pos hSR hκ (k + 1) (by omega) le_rfl
  obtain ⟨T₁, t₁, sv, hrun₁, hB₁, hreg₁, hfree₁, _, hsv, htD_gt, hl, hϖ₁, haP₁,
      ⟨t₀, ht₀, hcap₁, hslow₁, hnl₁⟩, hlen₁⟩ :=
    stageSystemR_landed K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext hD c pn
      hINIT Γ hSF hPSI1 δ hδ hSTEP hCH haman
  set tD := T₁.pl.ofSlow k (sv + c.D)
  have hdiffD : DifferentiableAt ℝ T₁.pl.ψ tD := by
    have hsm : ContDiffOn ℝ ∞ T₁.pl.ψ (Icc 0 t₁) := hrun₁.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hd := (hsm.differentiableOn (by simp)) tD ⟨by linarith, hl.le⟩
    exact hd.differentiableAt (Icc_mem_nhds (by linarith) hl)
  have hrunD := Tower.isPartialRun_restrict K hK χ₀ hχ η T T₁ b k c t₁ tD hrun₁ hmonoOn h01
      ⟨htD_gt.le, hl.le⟩ hdiffD
  have hregD : T₁.RunRegular k tD := hreg₁.mono hl.le
  obtain ⟨Tf, hrunf, hregf, hguard, hBf, htk1, hdsel, htm, hbase, hP, hms, hψ, _, _, _, hX, _,
      hRhat, _, _, _,
      hxc, hnode⟩ :=
    relabelR_run Cn K hK χ₀ hχ η T T₁ b k pn.β pn.Λ pn.aPrev c tD t₁ hl.le htD_gt hrunD hregD
      hrun₁ hreg₁ hB₁
      (fun h ↦ absurd h (by omega))
  obtain ⟨_, _, _, hfrak, hvarpi, hslow, hofSlow, _, hcross⟩ :=
    stageSystemR_extend_aux_scalars Tf T₁ k hbase hP hms hψ hX hRhat htm
  have hms1 : Tf.pl.manStart (k + 1) = T₁.pl.manStart (k + 1) := by rw [hms]
  have htDf : Tf.pl.t (k + 1) = Tf.pl.ofSlow k (sv + c.D) := by rw [htk1, hofSlow]
  have hsvf : Evolution.Tower.Crossed Tf.pl k sv := (hcross sv).mpr hsv
  have hϖf : 0 < Tf.pl.varpiS k := by rw [hvarpi]; exact hϖ₁
  have haPf : pn.aPrev = Tf.pl.frakAman k := by rw [hfrak]; exact haP₁
  have hrunf' : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K Tf k c pn.β pn.Λ pn.aPrev
      (Tf.pl.t (k + 1)) := by rw [htk1]; exact hrunf
  have hsr : T.IsStageRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K Tf k c pn.β pn.Λ pn.aPrev :=
    stageSystemR_extend_aux_stageRun T Tf k c pn.β pn.Λ pn.aPrev sv hrunf' hϖf hsvf htDf hdsel haPf
  have hcapD : tD - t₀ ≤ 0.05 /
      (T.pl.steerSched (k + 1) * (κc * Real.exp 0.123 * T.pl.Aflat k) ^ (1 / 6 : ℝ)) := by
    linarith
  have hslowf : Tf.pl.manStart (k + 1) ≤ t₀ →
      Tf.pl.varpiS k * (t₀ - Tf.pl.manStart (k + 1)) ≤ 3.7 := by
    rw [hms1, hvarpi]; exact hslow₁
  have hnlf : ∀ sv', Evolution.Tower.Crossed Tf.pl k sv' →
      Tf.pl.slow k t₀ ≤ sv' + c.D := fun sv' h ↦ by
    rw [hslow]; exact hnl₁ sv' ((hcross sv').mp h)
  have hlenBound : ∀ u, u ≤ t₁ → u ≤ T.pl.t k + (1.09 / T.pl.sigmaFlat (k - 1) +
      3.75 / (T.pl.steerSched (k + 1) *
        (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ))) := fun u hu ↦ hu.trans hlen₁
  have hamf : (Tf.pl.P (k + 1)).aPrev = Tf.pl.frakAman k :=
    ((stageSystemR_window_aux_pr hrunf).2.2.2.2).trans haPf
  have hrecD := stageSystemR_landed_aux_regen Cr Cε En Cn T Tf k pn.β pn.Λ pn.aPrev c hκ hmono
      hsteer hAflat t₀ tD
    ht₀.2 hrunf hcapD hslowf hnlf
    (fun ts ↦ Tf.LnodeGrow Cd (k + 1) (Tf.pl.tIn (k + 1)) ts ∧
            TowerEstimates.TowerData.ClassFacts Tf.pl k ts ∧
            (∃ (Cring : ℕ → ℝ) (εring : ℝ),
              RInputsRing (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T Tf b Kc k c pn.β pn.Λ pn.aPrev
              ts Cn Cε Cring εring ∧
              ∀ m, 1 ≤ m → m ≤ k → 0 < Cring m ∧
              2 * Cring m ≤ (Tf.pl.P m).gauge (Cn (Tf.pl.P m).β)) ∧
            StageExitRing T k Tf ts ∧
            (∀ m, 1 ≤ m → m ≤ k → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes Tf Cn m ts) ∧
            (Tf.pl.manStart (k + 1) ≤ ts → DressedManoeuvreRing Tf k ts tD) ∧
            (Tf.pl.manStart (k + 1) ≤ ts →
              ∀ s' ∈ Icc 0 (Tf.pl.slow k ts), |Tf.pl.realEps1 k s'| ≤ 0.0015 ∧
              |Tf.pl.realEps2 k s'| ≤ 0.0015 ∧ |Tf.pl.realEps3 k s'| ≤ 0.0015 ∧
              |Tf.pl.realLam k s'| ≤ 3.2e-4 ∧ |Tf.pl.realEta k s'| ≤ 1e-10) ∧
            (T.pl.t k < ts → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn Tf Cn k ts) ∧
            (Tf.pl.manStart (k + 1) ≤ ts → ∀ u ∈ Icc (Tf.pl.manStart (k + 1)) ts,
              0 < Tf.pl.growth (k + 1) u ∧
              (1 - 0.47) * Tf.pl.growth (k + 1) (Tf.pl.manStart (k + 1)) ≤ Tf.pl.growth (k + 1) u) ∧
            (∀ u ∈ Icc (T.pl.t k) ts, Tf.pl.growth (k + 1) u ≤ Real.exp (1 / 2) * Real.exp pn.Λ) ∧
            StageWindowRing T k Tf ts ∧
            (T.pl.t k < ts → ∀ t ∈ Icc (T.pl.t k) ts,
              |(Tf.nbg (k + 1) ts).kappaC t / (κc * Tf.conjFactor (k + 1) t) - 1| ≤ 1e-6 ∧
              |(Tf.nbg (k + 1) ts).kappaC t| ≤ 2 * κc)) (fun ts ↦ GwClause T Tf k pn.Λ ts)
    (fun _ _ ↦ hamf) (fun ts hts _ hel hov hw ↦
      ((fun h5 ↦
        ⟨h5.1, h5.2.1, ⟨h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2.1, h5.2.2.2.2.2.1, h5.2.2.2.2.2.2.1,
          h5.2.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.2.2.1,
          h5.2.2.2.2.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.2.2.2.2.2.1,
          h5.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩, h5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩)
      (hCH Tf tD hrunf hBf hregf (hlenBound tD hl.le) ts hts (fun _ ↦ haPf) hel hov hw)))
  obtain ⟨hG1, hG1'⟩ := hGROW Tf tD hrunf hBf hregf htD_gt (hlenBound tD hl.le) (fun s hs ↦
      ⟨(hrecD s hs).1, (hrecD s hs).2.1⟩)
  have hΛf : (Tf.pl.P (k + 1)).Λ = pn.Λ := hrunf.2.2.2.2.2.2.1
  have hGw : GwClause T Tf k pn.Λ tD := (hrecD tD ⟨htD_gt.le, le_rfl⟩).2.2.2
  have hG5 : ∀ u ∈ Icc (T.pl.t k) tD, 0 < Tf.pl.growth (k + 1) u :=
    fun u hu ↦ lt_trans (by norm_num) (hGw.1 u hu)
  have hG4 : ∀ u ∈ Icc (T.pl.t k) tD, Tf.pl.growth (k + 1) u * (Tf.pl.P (k + 1)).thetaSeed ≤
      32 * (Tf.pl.P (k + 1)).thetaPark :=
    fun u hu ↦ ampBound32_of_growth_le_exp (Tf.pl.P (k + 1)) _ 2 (by norm_num)
      (by rw [hΛf]; exact (hGw.2 u hu).le)
  refine ⟨Tf, hsr, hBf, by rw [htk1]; exact hlenBound tD hl.le,
      ⟨hrunf', by rw [htk1]; exact hregf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [htk1]; exact (hrunf.2.2.2.2.2.2.2.2.2.2.2.2.1).mono (Icc_subset_Icc_left ht0)
  · rw [htk1]; exact hregf.site
  · rw [htk1, hnode, hxc]; exact hfree₁ (k + 2) le_rfl tD htD_gt hl.le
  · rw [htk1]; exact hG1
  · rw [htk1]; exact hG4
  · rw [htk1]; exact hG5
  · rw [htk1]; exact hG1'
  · rw [htk1]; exact fun s hs ↦
        ⟨(hrecD s hs).1, (hrecD s hs).2.1, (hrecD s hs).2.2.1.1, (hrecD s hs).2.2.1.2.1,
          (hrecD s hs).2.2.1.2.2.1, (hrecD s hs).2.2.1.2.2.2.1, (hrecD s hs).2.2.1.2.2.2.2.1,
          (hrecD s hs).2.2.1.2.2.2.2.2.1, (hrecD s hs).2.2.1.2.2.2.2.2.2.1,
          (hrecD s hs).2.2.1.2.2.2.2.2.2.2.1, (hrecD s hs).2.2.1.2.2.2.2.2.2.2.2.1,
          (hrecD s hs).2.2.1.2.2.2.2.2.2.2.2.2.1, (hrecD s hs).2.2.1.2.2.2.2.2.2.2.2.2.2.1,
          (hrecD s hs).2.2.1.2.2.2.2.2.2.2.2.2.2.2, (hrecD s hs).2.2.2⟩
  intro hland
  obtain ⟨hrunf₁, hregf₁⟩ := hguard hland
  have hcap1 : t₁ - t₀ ≤ 0.05 /
      (T.pl.steerSched (k + 1) * (κc * Real.exp 0.123 * T.pl.Aflat k) ^ (1 / 6 : ℝ)) := hcap₁
  have hrec1 := stageSystemR_landed_aux_regen Cr Cε En Cn T Tf k pn.β pn.Λ pn.aPrev c hκ hmono
      hsteer hAflat t₀ t₁
    (ht₀.2.trans hl.le) hrunf₁ hcap1 hslowf hnlf
    (fun ts ↦ Tf.LnodeGrow Cd (k + 1) (Tf.pl.tIn (k + 1)) ts ∧
            TowerEstimates.TowerData.ClassFacts Tf.pl k ts ∧
            (∃ (Cring : ℕ → ℝ) (εring : ℝ),
              RInputsRing (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T Tf b Kc k c pn.β pn.Λ pn.aPrev
              ts Cn Cε Cring εring ∧
              ∀ m, 1 ≤ m → m ≤ k → 0 < Cring m ∧
              2 * Cring m ≤ (Tf.pl.P m).gauge (Cn (Tf.pl.P m).β)) ∧
            StageExitRing T k Tf ts ∧
            (∀ m, 1 ≤ m → m ≤ k → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes Tf Cn m ts) ∧
            (Tf.pl.manStart (k + 1) ≤ ts → DressedManoeuvreRing Tf k ts t₁) ∧
            (Tf.pl.manStart (k + 1) ≤ ts →
              ∀ s' ∈ Icc 0 (Tf.pl.slow k ts), |Tf.pl.realEps1 k s'| ≤ 0.0015 ∧
              |Tf.pl.realEps2 k s'| ≤ 0.0015 ∧ |Tf.pl.realEps3 k s'| ≤ 0.0015 ∧
              |Tf.pl.realLam k s'| ≤ 3.2e-4 ∧ |Tf.pl.realEta k s'| ≤ 1e-10) ∧
            (T.pl.t k < ts → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn Tf Cn k ts) ∧
            (Tf.pl.manStart (k + 1) ≤ ts → ∀ u ∈ Icc (Tf.pl.manStart (k + 1)) ts,
              0 < Tf.pl.growth (k + 1) u ∧
              (1 - 0.47) * Tf.pl.growth (k + 1) (Tf.pl.manStart (k + 1)) ≤ Tf.pl.growth (k + 1) u) ∧
            (∀ u ∈ Icc (T.pl.t k) ts, Tf.pl.growth (k + 1) u ≤ Real.exp (1 / 2) * Real.exp pn.Λ) ∧
            StageWindowRing T k Tf ts ∧
            (T.pl.t k < ts → ∀ t ∈ Icc (T.pl.t k) ts,
              |(Tf.nbg (k + 1) ts).kappaC t / (κc * Tf.conjFactor (k + 1) t) - 1| ≤ 1e-6 ∧
              |(Tf.nbg (k + 1) ts).kappaC t| ≤ 2 * κc)) (fun ts ↦ GwClause T Tf k pn.Λ ts)
    (fun _ _ ↦ hamf) (fun ts hts _ hel hov hw ↦
      ((fun h5 ↦
        ⟨h5.1, h5.2.1, ⟨h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2.1, h5.2.2.2.2.2.1, h5.2.2.2.2.2.2.1,
          h5.2.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.2.2.1,
          h5.2.2.2.2.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.2.2.2.2.2.1,
          h5.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩, h5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩)
      (hCH Tf t₁ hrunf₁ hBf hregf₁ (hlenBound t₁ le_rfl) ts hts (fun _ ↦ haPf) hel hov hw)))
  refine ⟨t₁ - tD, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · rw [htk1, show tD + (t₁ - tD) = t₁ by ring]; exact hrunf₁
  · rw [htk1, show tD + (t₁ - tD) = t₁ by ring]; exact (hrunf₁.2.2.2.2.2.2.2.2.2.2.2.2.1).mono
        (Icc_subset_Icc_left ht0)
  · rw [htk1, show tD + (t₁ - tD) = t₁ by ring]; exact hregf₁.site
  · rw [htk1, show tD + (t₁ - tD) = t₁ by ring]; exact hregf₁
  · rw [htk1, show tD + (t₁ - tD) = t₁ by ring]; exact fun s hs ↦
        ⟨(hrec1 s hs).1, (hrec1 s hs).2.1, (hrec1 s hs).2.2.1.1, (hrec1 s hs).2.2.1.2.1,
          (hrec1 s hs).2.2.1.2.2.1, (hrec1 s hs).2.2.1.2.2.2.1, (hrec1 s hs).2.2.1.2.2.2.2.1,
          (hrec1 s hs).2.2.1.2.2.2.2.2.1, (hrec1 s hs).2.2.1.2.2.2.2.2.2.1,
          (hrec1 s hs).2.2.1.2.2.2.2.2.2.2.1, (hrec1 s hs).2.2.1.2.2.2.2.2.2.2.2.1,
          (hrec1 s hs).2.2.1.2.2.2.2.2.2.2.2.2.1, (hrec1 s hs).2.2.1.2.2.2.2.2.2.2.2.2.2.1,
          (hrec1 s hs).2.2.1.2.2.2.2.2.2.2.2.2.2.2, (hrec1 s hs).2.2.2⟩

end StageFamily
end Tower
end EulerBlowup.Ring
