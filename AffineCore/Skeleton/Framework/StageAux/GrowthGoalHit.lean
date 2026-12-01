/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Construction.StageAnalysis.GrowthGoals
import AffineCore.Skeleton.Framework.StageAux.ScheduleAux
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.ReadoutAt
import AffineCore.Skeleton.Construction.StageAnalysis.GrowthRun
import AffineCore.Skeleton.Construction.StageAnalysis.GrowthHit
import AffineCore.Skeleton.Framework.StageAux.RecoverGTop.CoefficientRates
import AffineCore.Skeleton.Framework.StageAux.Conclusions
public import AffineCore.Skeleton.Leaves.GExpansionRec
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
# The hit clause of step G

We prove the goal `GoalHit` of step G, the hit time of the growth along the whole kick family, from
the hit-time claim `GExpansion.HitTauClaim`. `hit_clauses_of_claim` turns the claim into the clauses
of `GrowthHit`: the growth lasts `L / Γ` up to a relative `kTau εs`, at least `1/Γ`, and the whole
stage fits in `(1 + kStageLen εs)(1 + 2/L + 1/L^2) / σ`. `goalHit_of_gamma` gets the claim from the
growth-rate window along the growth solution (`along_growth`).
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GrowthGoalHit

open AffineCore.StageAnalysis AffineCore.Leaves AffineCore.Construction.StageAnalysis.GrowthGoals

/-- From the hit-time claim with `2 Kg ≤ kTau` and `Klen ≤ kStageLen`: the growth length `tA - tIn`
is within `kTau εs` of `L / Γ`, `Γ > 0`, `tIn + 1/Γ ≤ tA`, and
`tA - tIn + (2 + 1/Lam)/Γ ≤ (1 + kStageLen εs)(1 + 2/L + 1/L^2) / σ`. -/
private theorem hit_clauses_of_claim {Kg Klen εs Γ L σ rate tIn tA Lam kTau kStageLen : ℝ}
    (hclaim : GExpansion.HitTauClaim Kg Klen εs Γ L σ rate (tA - tIn))
    (hΓ : 0 < Γ) (hL : 0 < L) (hσ : 0 < σ) (hεs : 0 ≤ εs) (hLam : Lam = L)
    (hKtau : 2 * Kg ≤ kTau) (hKlen : Klen ≤ kStageLen) :
    (Window.relTol (kTau * εs)).MemScaled (L / Γ) (tA - tIn) ∧
      0 < Γ ∧ tIn + Γ⁻¹ ≤ tA ∧
      tA - tIn + (2 + Lam⁻¹) / Γ ≤ (1 + kStageLen * εs) * (1 + 2 / L + 1 / L ^ 2) / σ := by
  obtain ⟨-, ⟨hlo, hhi⟩, hramp, hlen⟩ := hclaim
  -- `τ ≥ Γ⁻¹ > 0`, so the left side of the length clause is positive, and so is `1 + Klen εs`.
  have hKlen0 : 0 ≤ 1 + Klen * εs := by
    have h1 : 0 < tA - tIn + (2 + L⁻¹) / Γ := by
      have : 0 < Γ⁻¹ := inv_pos.mpr hΓ
      have : 0 < (2 + L⁻¹) / Γ := div_pos (by positivity) hΓ
      linarith
    exact ((div_pos_iff_of_pos_right hσ).mp (h1.trans_le hlen)).le
  have hLG : 0 ≤ L / Γ := div_nonneg hL.le hΓ.le
  have hk : 2 * Kg * εs ≤ kTau * εs := mul_le_mul_of_nonneg_right hKtau hεs
  refine ⟨⟨?_, ?_⟩, hΓ, by linarith, ?_⟩
  · change (1 - kTau * εs) * (L / Γ) ≤ tA - tIn
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith) hLG) hlo
  · change tA - tIn ≤ (1 + kTau * εs) * (L / Γ)
    exact hhi.trans (mul_le_mul_of_nonneg_right (by linarith) hLG)
  · rw [hLam]
    have h1 : (1 + Klen * εs) / σ ≤ (1 + kStageLen * εs) / σ :=
      div_le_div_of_nonneg_right (by nlinarith) hσ.le
    have h2 : (1 + kStageLen * εs) / σ ≤ (1 + kStageLen * εs) * (1 + 2 / L + 1 / L ^ 2) / σ := by
      have hk0 : 0 ≤ 1 + kStageLen * εs := hKlen0.trans (by nlinarith)
      have h1L : (1 : ℝ) ≤ 1 + 2 / L + 1 / L ^ 2 := by
        have : 0 ≤ 2 / L := by positivity
        have : 0 ≤ 1 / L ^ 2 := by positivity
        linarith
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hk0 h1L) hσ.le
    exact hlen.trans (h1.trans h2)

/-- In standing, with the stage conclusions, the hit-time claim at layer `j + 1` for constants
`2K ≤ kTau` and `Klen ≤ kStageLen` gives `GoalHit`. -/
private theorem goalHit_of_claimK (d : LeafData) (hst : GenStanding d) (hC : Concl d)
    {K Klen rate : ℝ}
    (hclaim : GExpansion.HitTauClaim K Klen d.epsS
      (d.S.Gam d.P d.N1 d.k (d.j + 1)) (logGain d.P d.N1 d.k (d.j + 1)) (d.S.sigma (d.j - 1)) rate
      (d.S.tA (d.j + 1) - d.S.tIn (d.j + 1)))
    (hKtau : 2 * K ≤ d.L.kTau) (hKlen : Klen ≤ d.L.kStageLen) :
    GoalHit d := by
  intro lam hlam _ hBJ _ _ _ _
  have hT := Protocol.familyReadout_times d.W d.P d.N1 d.k (d.j + 1) lam
  have htIn : (famR d lam).tIn (d.j + 1) = d.S.tIn (d.j + 1) := by rfl
  have htA : (famR d lam).tA (d.j + 1) = d.S.tA (d.j + 1) := by rfl
  have hσeq : (famR d lam).sigma = d.S.sigma := hT.2.2.2.2.2.2
  have hGam : (famR d lam).Gam d.P d.N1 d.k (d.j + 1) = d.S.Gam d.P d.N1 d.k (d.j + 1) := by rfl
  have hsch := hst.sched
  have hLam : SkeletonReadout.Lam d.P d.N1 d.k (d.j + 1) = logGain d.P d.N1 d.k (d.j + 1) := by
    change steerRate d.P (d.j + 1) (logGain d.P d.N1 d.k (d.j + 1)) = _
    exact ScheduleAux.steerRate_eq d.P (d.j + 1) (by omega) _
  have hσ : 0 < d.S.sigma (d.j - 1) := hst.hH.sigma_pos (d.j - 1) (by omega)
  obtain ⟨hwin, hΓ, hramp, hlen⟩ :=
    hit_clauses_of_claim hclaim hsch.Gam_pos hsch.logGain_pos hσ hst.hεs.le hLam
    hKtau hKlen
  refine ⟨Construction.StageAnalysis.GrowthHit.goalHit_strictMono_of_standing d hst hC
      hlam hBJ, ?_, ?_, ?_, ?_⟩
  · rw [hGam, htA, htIn]; exact hwin
  · rw [hGam]; exact hΓ
  · rw [hGam, htA, htIn]; exact hramp
  · rw [hGam, htA, htIn, hσeq, show d.j + 1 - 2 = d.j - 1 by omega]; exact hlen

/-- In standing, with the stage conclusions, the growth solution is a growth run up to the horizon
`thor`. -/
private theorem along_growth (d : LeafData) (hst : GenStanding d) (hC : Concl d) :
    GExpansion.Along d (Protocol.Readout.stageSetup d.pd d.j).thor
      ((Protocol.Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th) := by
  have htt : (Protocol.Readout.stageSetup d.pd d.j).thor ∈
      Icc (Protocol.Readout.stageSetup d.pd d.j).tin (Protocol.Readout.stageSetup d.pd d.j).thor :=
    ⟨concl_tin_le_thor hC, le_rfl⟩
  exact ⟨Construction.StageAnalysis.GrowthRun.growth_solvesOn d hC htt,
    Construction.StageAnalysis.GrowthRun.growth_tin d,
    Construction.StageAnalysis.GrowthRun.growth_inAssumed d hst hC,
    fun t ht ↦ RecoverGTop.growthRecAt_of_recovered d hst
      (Construction.StageAnalysis.GrowthRun.growth_inRecovered d hC t ht)⟩

/-- In standing `(1 + 2 kGrowthRate εs)(1 + 2 εs) ≤ CS`. -/
private theorem CS_fit_of_letters (d : LeafData) (hst : GenStanding d) :
    (1 + 2 * (d.L.kGrowthRate * d.epsS)) * (1 + 2 * d.epsS) ≤ d.W.CS := by
  have h1 := hst.hsmall.hit_fit
  have h2 := hst.hsmall.hit_prod1
  have hε := hst.hεs.le
  have hK := hst.hL.kGrowthRate_pos.le
  have hCS := hst.hW.CS_gt
  nlinarith [mul_nonneg hK hε, mul_nonneg (mul_nonneg hK hε) hε]

/-- In standing the constant `kEpsA + kGrowthDrift + 2 K_og + 2 kGrowthDrift` of the rate window is
nonnegative and at most `kGamma - 1`. -/
private theorem Kgam_le (d : LeafData) (hst : GenStanding d) :
    0 ≤ (d.L.kEpsA + d.L.kGrowthDrift + 2 * GExpansion.K_og d.W) + 2 * d.L.kGrowthDrift ∧
      (d.L.kEpsA + d.L.kGrowthDrift + 2 * GExpansion.K_og d.W) + 2 * d.L.kGrowthDrift + 1 ≤
        d.L.kGamma := by
  have h := hst.hDom.kGamma_domG
  have := hst.hL.kEpsA_pos; have := hst.hL.kGrowthDrift_pos; have := hst.hW.Cvth_gt
  unfold GExpansion.K_og
  constructor <;> nlinarith

/-- In standing, with the stage conclusions, the hit-time row and the rate-window row of the growth
expansion give `GoalHit`. -/
theorem goalHit_of_gamma (d : LeafData) (hst : GenStanding d) (hC : Concl d)
    (hHTg : Leaves.GexpHitTauOfGammaRec) (hgam : Leaves.GexpGammaRec) : GoalHit d := by
  obtain ⟨hK0, hKle⟩ := Kgam_le d hst
  have hε := hst.hεs.le
  have hε4 : d.eps ≤ 1 / 4 := hst.hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hhalf : ((d.L.kEpsA + d.L.kGrowthDrift + 2 * GExpansion.K_og d.W) + 2 * d.L.kGrowthDrift) *
      d.epsS ≤ 1 / 2 := by
    have := hst.hsmall.gamma_half
    nlinarith
  have halong := along_growth d hst hC
  have hwin := hgam d _ _ hst halong hhalf
  have hKR : ((d.L.kEpsA + d.L.kGrowthDrift + 2 * GExpansion.K_og d.W) + 2 * d.L.kGrowthDrift) + 2 ≤
      d.L.kGrowthRate := by
    have h1 := hst.hDom.au_dom
    have := hst.hL.kLogCoef_pos; have := hst.hL.kGamma_pos
    linarith
  have hKbig : ((d.L.kEpsA + d.L.kGrowthDrift + 2 * GExpansion.K_og d.W) + 2 * d.L.kGrowthDrift) +
      d.L.kLogCoef * d.epsS + 1 ≤
      ((d.L.kEpsA + d.L.kGrowthDrift + 2 * GExpansion.K_og d.W) + 2 * d.L.kGrowthDrift) + 2 := by
    have := hst.hsmall.logCoef_eps
    linarith
  have hKtau :
      2 * (((d.L.kEpsA + d.L.kGrowthDrift + 2 * GExpansion.K_og d.W) + 2 * d.L.kGrowthDrift) + 2) ≤
      d.L.kTau := by
    have h1 := hst.hDom.kTau_dom
    have h2 := hst.hDom.kEigen_domG
    have := hst.hL.kLogCoef_pos; have := hst.hL.kRhoIncr_pos; have := hst.hL.kEpsA_pos
    have := hst.hL.kGrowthDrift_pos; have := hst.hW.Cvth_gt
    unfold GExpansion.K_og
    linarith
  have hKR0 :
      0 ≤
      (d.L.kGrowthRate - (((d.L.kEpsA + d.L.kGrowthDrift + 2 * GExpansion.K_og d.W) +
        2 * d.L.kGrowthDrift) + 2)) * d.epsS := mul_nonneg (by linarith) hε
  have hp1 :
      6 * (((d.L.kEpsA + d.L.kGrowthDrift + 2 * GExpansion.K_og d.W) + 2 * d.L.kGrowthDrift) + 2) *
      d.epsS ≤ 1 := by
    have := hst.hsmall.hit_prod1; nlinarith
  have hp2 :
      (4 * (((d.L.kEpsA + d.L.kGrowthDrift + 2 * GExpansion.K_og d.W) + 2 * d.L.kGrowthDrift) + 2) +
        8) * d.epsS ≤ 1 := by
    have := hst.hsmall.hit_prod2; nlinarith
  have hCS :
      (1 +
        2 *
        ((((d.L.kEpsA + d.L.kGrowthDrift + 2 * GExpansion.K_og d.W) + 2 * d.L.kGrowthDrift) + 2) *
          d.epsS)) * (1 + 2 * d.epsS) ≤ d.W.CS := by
    have h := CS_fit_of_letters d hst
    have :
        (1 +
          2 *
          ((((d.L.kEpsA + d.L.kGrowthDrift + 2 * GExpansion.K_og d.W) + 2 * d.L.kGrowthDrift) + 2) *
            d.epsS)) * (1 + 2 * d.epsS) ≤
        (1 + 2 * (d.L.kGrowthRate * d.epsS)) * (1 + 2 * d.epsS) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    exact this.trans h
  have h :=
    hHTg d _ _ (((d.L.kEpsA + d.L.kGrowthDrift + 2 * GExpansion.K_og d.W) + 2 * d.L.kGrowthDrift) +
        2) hst halong hwin hK0 (by linarith) hKbig hp1 hp2 hCS
  have hlt : (Protocol.Readout.stageSetup d.pd d.j).tin <
      (Protocol.Readout.stageSetup d.pd d.j).thor := (tin_lt_ta hC).trans_le (ta_le_thor hC)
  have hmid : ((Protocol.Readout.stageSetup d.pd d.j).tin +
      (Protocol.Readout.stageSetup d.pd d.j).thor) / 2 ∈
      Ioo (Protocol.Readout.stageSetup d.pd d.j).tin
      (Protocol.Readout.stageSetup d.pd d.j).thor := by
    grind
  have hclaim := h _ hmid
  have hG : RecoverGTop.GamTopG d = d.S.Gam d.P d.N1 d.k (d.j + 1) := by rfl
  have hL : RecoverGTop.LTopG d = logGain d.P d.N1 d.k (d.j + 1) := rfl
  have hta : ODE.hitTime (fun s ↦
      Readings.Pamp ((Protocol.Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th s)
      (Fin.last d.j))
      (Protocol.Readout.stageSetup d.pd d.j).inp.target (Protocol.Readout.stageSetup d.pd d.j).tin
        (Protocol.Readout.stageSetup d.pd d.j).thor - (Protocol.Readout.stageSetup d.pd d.j).tin =
        d.S.tA (d.j + 1) - d.S.tIn (d.j + 1) := by
    rfl
  rw [hG, hL, hta] at hclaim
  have hKlen :
      4 * (((d.L.kEpsA + d.L.kGrowthDrift + 2 * GExpansion.K_og d.W) + 2 * d.L.kGrowthDrift) + 2) +
      8 ≤ d.L.kStageLen := by
    have := hst.hDom.kStageLen_domG; linarith
  exact goalHit_of_claimK d hst hC hclaim hKtau hKlen

end GrowthGoalHit
end StageAux
end Skeleton
end AffineCore
