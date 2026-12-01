/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed
import EulerBlowup.StageStep.StepRecordsR.Suppliers
import EulerBlowup.StageStep.NextStage.CentreRows.GrowingNode
import EulerBlowup.StageStep.NextStage.NodeRows
import EulerBlowup.StageStep.NextStage.StandingFacts
import EulerBlowup.StageStep.NextStage.StandingFacts.AngleBound
import EulerBlowup.StageStep.NextStage.Stretching

public import EulerBlowup.StageStep.StageFamily.ChainStep.Inputs
public import EulerBlowup.StageStep.StepRecordsR.FrameSuppliers.LawsAndFloors

/-!
# The chain step and the bootstrap

The ring Theorem H gives the chain step hypothesis `hCH_of_chain_at` and the bootstrap hypothesis
`hBOOT_of_bootstrap` of the stage family, with the base layer jet bounds and the scale of the new
layer as the last batch of inputs (`hCH_of_chain_at_aux_feedC`). Two stage members of the same
control agree up to the earlier end time (`stageMembers_unique_of_Lr`). The uniqueness of stage
runs and the Hessian bounds are in `EulerBlowup.StageStep.StageFamily.ChainStep.Hessian`, the
other inputs to Theorem H in `EulerBlowup.StageStep.StageFamily.ChainStep.Inputs`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower
open BoussinesqBlowup.Layer
section StageLrChain
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
  (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts)
  (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext : ℝ)
  (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
    (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
  (hNR : NodeRowsBound g κc Pr K hK χ₀ hχ η b Cr Cd En EnFloor NEn NCd Nrow)
  (hη : ReducedSystem.SteerCutoff η) (hηb : ∀ s ≥ 0, b.η s = η (s / g.R₀))
  (hlam : ∀ (aPrev' : ℝ) (c : Tower.ControlMember Tower.flatScheme)
    (T' : TowerData g κc Pr) (t₁ : ℝ),
    T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrev' t₁ →
    NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤ Real.log ((T'.pl.P (k + 1)).N) ∧
    T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
    Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
    T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β) ∧
    5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N))
  (CM : ℕ → ℝ)
  (hthr : RingThresholdHyps κc Pr K hK χ₀ hχ η NStar Cr Cn Cε En EnFloor b CM)
  (hhalf : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → j ≤ k + 1 → NStar (T'.pl.P j).β ≤ T'.pl.N j →
    T'.gaugeL En j ≤ T'.gaugeL Cn j / 2)
  (hthrEn : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → j ≤ k + 1 → NStar (T'.pl.P j).β ≤
    T'.pl.N j → NEn (T'.pl.P j).β ≤ T'.pl.N j)
  (hthrCd : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → j ≤ k + 1 → NStar (T'.pl.P j).β ≤
    T'.pl.N j → NCd (T'.pl.P j).β ≤ T'.pl.N j)
  (hlogN4 : ∀ j, 1 ≤ j → j ≤ k → 4 ≤ Real.log (T.pl.N j))
  (hR : ∀ (aPrev' : ℝ) (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ),
    T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrev' t₁ →
    T'.BaseOKRing Cn b → T'.RunRegular k t₁ →
    (NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤ Real.log ((T'.pl.P (k + 1)).N) ∧
      T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
      Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
      T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β) ∧
      5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N)) →
    t₁ ≤ T.pl.t k + (1.09 / T.pl.sigmaFlat (k - 1) +
      3.75 / (T.pl.steerSched (k + 1) *
        (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ))) →
    ∀ s ∈ Icc (T.pl.t k) t₁, (T'.pl.manStart (k + 1) ≤ s → aPrev' = T'.pl.frakAman k) →
    (∀ s' ∈ Icc (T.pl.t k) s, StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k
      s' ∧ StageCarried Cn T T' k s') →
    TowerEstimates.TowerData.ClassFacts T'.pl k s → WindowsEvalRing Cn T'.pl k s)
  (pn : LayerParams) (hpnβ : pn.β = βnext) (hpnΛ : pn.Λ = Λnext)
    (hpns : pn.steer = T.pl.steerSched (k + 1))
  (hpa : κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ pn.aPrev ∧
    pn.aPrev ≤ κc * (Real.exp 0.123 * T.pl.Aflat k))
  (hlamP : NStar pn.β ≤ pn.N ∧ 2 * Real.log (T.pl.N k) ≤ Real.log pn.N ∧
    T.pl.sigmaFlat k ≤ pn.N ^ (pn.β / 4) ∧ Real.exp 1 ≤ pn.N ∧
    T.pl.N k ≤ (Real.log pn.N / (2 * pn.β)) ^ (4 / (T.pl.P k).β) ∧
    5.07 * pn.β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log pn.N)
  (c : Tower.ControlMember Tower.flatScheme)
  (hGF : ∀ (T' : TowerData g κc Pr) (t₁ : ℝ),
    T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev t₁ →
    T'.BaseOKRing Cn b → T'.RunRegular k t₁ →
    t₁ ≤ T.pl.t k + (1.09 / T.pl.sigmaFlat (k - 1) +
      3.75 / (T.pl.steerSched (k + 1) *
        (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ))) →
    (∀ w ∈ Icc (T.pl.t k) t₁, T.pl.t k < w →
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev w →
      T'.RunRegular k w →
      (T'.pl.manStart (k + 1) ≤ w → 0 < T'.pl.varpiS k) → 0 < T'.pl.psi0 (k + 1) →
      T'.pl.psi0 (k + 1) ≤ 1 / 800 →
      (T'.pl.manStart (k + 1) ≤ w → T'.pl.slow k w ≤ 4) →
      (T'.pl.manStart (k + 1) ≤ w → DressedManoeuvreRing T' k w t₁) →
      (∀ u ∈ Icc (T.pl.t k) w, 0 < T'.pl.growth (k + 1) u) →
      StageWindowRing T k T' w →
      (T'.pl.manStart (k + 1) ≤ w →
        0.63 ≤ T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) /
          T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ∧
          T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
            (T'.pl.manStart (k + 1)) ≤ 3 / 2) →
      (∀ s ∈ Icc (T.pl.t k) w, ContinuousOn (T'.nbg (k + 1) s).mu
        (Icc (T'.nbg (k + 1) s).tIn (T'.nbg (k + 1) s).τ)) →
      (∀ sv : ℝ, Evolution.Tower.Crossed T'.pl k sv → T'.pl.slow k w ≤ sv + c.D + 1 / 20) →
      (w < T'.pl.manStart (k + 1) → ∀ s ∈ Ioc (T.pl.t k) w,
        (0.9967 * T'.pl.sigmaFlat k ≤ (T'.nbg (k + 1) s).sigma κc ∧ (T'.nbg (k + 1) s).sigma κc ≤
          1.0032 * T'.pl.sigmaFlat k) ∧
        (∀ R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) s),
          T'.IsKinOnRing (k + 1) s R →
          (ContinuousOn R.ac (Icc (T'.nbg (k + 1) s).tIn (T'.nbg (k + 1) s).τ) ∧
            ContinuousOn R.bc (Icc (T'.nbg (k + 1) s).tIn (T'.nbg (k + 1) s).τ)) ∧
          ∀ u ∈ Icc (T.pl.t k) s, 0 < R.ac u ∧ R.ac u ≤ 1.32 ∧ 0 < R.bc u ∧
            (u ≤ T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc → R.ac u ≤ 3 / 2 ∧ |R.bc u| ≤ 3 / 2)) ∧
        (∀ u ∈ Icc (T.pl.t k) s,
          T'.pl.whatD (k + 1) u ≤ (0.32 / T'.pl.psi0 (k + 1)) * T'.pl.growth (k + 1) u ∧
          (T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc ≤ u → 0.619 * T'.pl.growth (k + 1) u ≤
            T'.pl.whatD (k + 1) u)) ∧
        (∀ u ∈ Icc (T.pl.t k) s,
          1 ≤ T'.pl.growth (k + 1) u ∧ 0 ≤ T'.pl.whatD (k + 1) u ∧ T'.pl.whatD (k + 1) u ≤
            1.44 * T'.pl.growth (k + 1) u)) →
      ∃ C' : ℝ, 0 < C' ∧ C' < 1000 / T'.pl.psi0 (k + 1) ^ 2 ∧ T'.pl.H1m (k + 1) C' w) ∧
    (∀ w ∈ Icc (T.pl.t k) t₁, T.pl.t k < w → T'.pl.manStart (k + 1) ≤ w →
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev w →
      T'.RunRegular k w →
      0 < T'.pl.varpiS k → 0 < T'.pl.psi0 (k + 1) → T'.pl.psi0 (k + 1) ≤ 1 / 800 →
      T'.pl.slow k w ≤ 4 →
      DressedManoeuvreRing T' k w t₁ →
      (∀ u ∈ Icc (T.pl.t k) w, 0 < T'.pl.growth (k + 1) u) →
      StageWindowRing T k T' w →
      (0.63 ≤ T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) /
        T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ∧
        T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
          (T'.pl.manStart (k + 1)) ≤ 3 / 2) →
      (∀ s ∈ Icc (T.pl.t k) w, ContinuousOn (T'.nbg (k + 1) s).mu
        (Icc (T'.nbg (k + 1) s).tIn (T'.nbg (k + 1) s).τ)) →
      (∀ sv : ℝ, Evolution.Tower.Crossed T'.pl k sv → T'.pl.slow k w ≤ sv + c.D + 1 / 20) →
      ∀ u ∈ Icc (T'.pl.manStart (k + 1)) w, 0 < T'.pl.growth (k + 1) u ∧
      (1 - 0.47) * T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ≤ T'.pl.growth (k + 1) u) ∧
    (∀ w ∈ Icc (T.pl.t k) t₁, T.pl.t k < w →
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev w →
      T'.RunRegular k w →
      (T'.pl.manStart (k + 1) ≤ w → 0 < T'.pl.varpiS k) → 0 < T'.pl.psi0 (k + 1) →
      T'.pl.psi0 (k + 1) ≤ 1 / 800 →
      (T'.pl.manStart (k + 1) ≤ w → T'.pl.slow k w ≤ 4) →
      (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
      (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
        StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
        Tower.StageH2 T'.pl k u) →
      (∀ s ∈ Icc (T.pl.t k) w, StageRecords
        (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k s) →
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cr k w →
      (T'.pl.manStart (k + 1) ≤ w → DressedManoeuvreRing T' k w t₁) →
      (∀ u ∈ Icc (T.pl.t k) w, 0 < T'.pl.growth (k + 1) u) →
      StageWindowRing T k T' w →
      (T'.pl.manStart (k + 1) ≤ w →
        0.63 ≤ T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) /
          T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ∧
          T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
            (T'.pl.manStart (k + 1)) ≤ 3 / 2) →
      (∀ s ∈ Icc (T.pl.t k) w, ContinuousOn (T'.nbg (k + 1) s).mu
        (Icc (T'.nbg (k + 1) s).tIn (T'.nbg (k + 1) s).τ)) →
      (∀ t ∈ Icc (T.pl.t k) w, |(T'.nbg (k + 1) w).kappaC t / (κc * T'.conjFactor (k + 1) t) - 1| ≤
        1e-6 ∧ |(T'.nbg (k + 1) w).kappaC t| ≤ 2 * κc) →
      (∀ sv : ℝ, Evolution.Tower.Crossed T'.pl k sv → T'.pl.slow k w ≤ sv + c.D + 1 / 20) →
      ∀ u ∈ Icc (T.pl.t k) w, T'.pl.growth (k + 1) u ≤ Real.exp (1 / 2) * Real.exp pn.Λ) ∧
    (∀ w ∈ Icc (T.pl.t k) t₁,
      T.pl.t k < w →
      (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
      (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
        StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
        Tower.StageH2 T'.pl k u) →
      (∀ u ∈ Icc (T.pl.t k) w, 0 < T'.pl.growth (k + 1) u) →
      (∀ u ∈ Icc (T.pl.t k) w, T'.pl.growth (k + 1) u * (T'.pl.P (k + 1)).thetaSeed ≤
        32 * (T'.pl.P (k + 1)).thetaPark) →
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cr k w) ∧
    (∀ w ∈ Icc (T.pl.t k) t₁,
      T.pl.t k < w →
      (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
      (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
        StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
        Tower.StageH2 T'.pl k u) →
      (∀ u ∈ Icc (T.pl.t k) w, 0 < T'.pl.growth (k + 1) u) →
      (∀ u ∈ Icc (T.pl.t k) w, T'.pl.growth (k + 1) u * (T'.pl.P (k + 1)).thetaSeed ≤
        32 * (T'.pl.P (k + 1)).thetaPark) →
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cn k w) ∧
    (∀ w ∈ Icc (T.pl.t k) t₁,
      T.pl.t k < w →
      (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
      (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
        StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
        Tower.StageH2 T'.pl k u) →
      ∀ w' ∈ Ioc (T.pl.t k) w, ∫ t in (T'.nbg (k + 1) w').tIn..(T'.nbg (k + 1) w').τ,
        |(T'.nbg (k + 1) w').mu t| ≤ 1e-7))
include hK hχ hD hNR hη hηb hlam hthr hhalf hthrEn hthrCd hlogN4 hR hpnβ hpnΛ hpns hpa hlamP hGF

omit hη hηb hhalf hthrEn hthrCd hpns hlamP hGF in
/-- Third batch of inputs to the ring Theorem H: the base layer jet bounds along the run, the scale
of the new layer below `R₀/10`, and the stretching integrals of the node backgrounds bounded by
`2 DmuR`. -/
private theorem hCH_of_chain_at_aux_feedC
    (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev t₁)
    (hB' : T'.BaseOKRing Cn b)
    (hreg : T'.RunRegular k t₁)
    (hlenS : t₁ ≤ T.pl.t k + (1.09 / T.pl.sigmaFlat (k - 1) +
        3.75 / (T.pl.steerSched (k + 1) *
          (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ)))) :
      (8 * (T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k +
        T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1) * g.r₀⁻¹ ≤ 1e-11) ∧
      (12 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 +
        T'.pl.N k ^ (-2 + 2 * T'.betaL k) * T'.gaugeL Cn k +
        T'.pl.N (k + 1) ^ (-2 + 2 * T'.betaL (k + 1)) * T'.gaugeL Cn (k + 1)) / g.r₀ +
        (T'.pl.base.A0 * (2 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1) +
          T'.pl.N k ^ (-2 + 2 * T'.betaL k) * T'.gaugeL Cn k +
        T'.pl.N (k + 1) ^ (-2 + 2 * T'.betaL (k + 1)) * T'.gaugeL Cn (k + 1)) +
        ∑ i ∈ Finset.Icc 1 k, |CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ 0| *
        Real.log (T'.pl.P i).N ^ |CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ 0| *
          (T'.pl.P i).thetaPark) / b.Gbar0 ≤ 5e-7) ∧
      (∀ m, 1 ≤ m → m ≤ k →
        12 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 +
          T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m) / g.r₀ +
        (T'.pl.base.A0 * (2 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1) +
          T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m) +
        ∑ i ∈ Finset.Icc 1 k, |CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ 0| *
        Real.log (T'.pl.P i).N ^ |CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ 0| *
          (T'.pl.P i).thetaPark) / b.Gbar0 ≤ 5e-7) ∧
      (NcrNthrRingOf g K hK Pr (T'.pl.P k).β (Cr (T'.pl.P k).β) χ₀ hχ ≤ T'.pl.N k) ∧
      (NcrCRingOf g K hK Pr (T'.pl.P k).β (Cr (T'.pl.P k).β) χ₀ hχ *
        Real.log (T'.pl.N k) ^ NcrCRingOf g K hK Pr (T'.pl.P k).β (Cr (T'.pl.P k).β) χ₀ hχ *
        (3.4 * T'.pl.sigmaFlat k * T'.pl.N k ^ (-1 + 4 * (T'.pl.P k).β) +
        T'.pl.N k ^ (T'.pl.P k).β * (T'.pl.P k).gauge (max (Cr (T'.pl.P k).β) 0) *
        (T'.pl.N k ^ (-1 + 2 * (T'.pl.P k).β) + T'.pl.N k ^ (-1 + 9 / 4 * (T'.pl.P k).β))) ≤
        T'.pl.N k ^ (-(3 * (T'.pl.P k).β / 2)) * T'.gaugeL Cε k * T'.pl.sigmaFlat k * T'.pl.N k ^
          (-(1 / 2 : ℝ)) ∧
        T'.gaugeL En k ≤ T'.pl.N k ^ ((T'.pl.P k).β / 4)) ∧
      (NnrNthrRingOf g K hK Pr (T'.pl.P k).β (Cr (T'.pl.P k).β) χ₀ hχ ≤ T'.pl.N k) ∧
      (NnrCRingOf g K hK Pr (T'.pl.P k).β (Cr (T'.pl.P k).β) χ₀ hχ *
        Real.log (T'.pl.N k) ^ NnrCRingOf g K hK Pr (T'.pl.P k).β (Cr (T'.pl.P k).β) χ₀ hχ *
        (3.4 * T'.pl.sigmaFlat k * T'.pl.N k ^ (-1 + 4 * (T'.pl.P k).β) +
        T'.pl.N k ^ (T'.pl.P k).β * (T'.pl.P k).gauge (max (Cr (T'.pl.P k).β) 0) *
        (T'.pl.N k ^ (-1 + 2 * (T'.pl.P k).β) + T'.pl.N k ^ (-1 + 9 / 4 * (T'.pl.P k).β))) ≤
        T'.epsJRing Cε k * T'.pl.N k ^ (-(1 - 6 * (T'.pl.P k).β)) * T'.pl.sigmaFlat k ∧
        T'.gaugeL En k ≤ T'.pl.N k ^ ((T'.pl.P k).β / 4)) ∧
      (T'.gaugeL Cε k ≤ T'.pl.N k ^ ((T'.pl.P k).β / 4)) ∧
      (T'.gaugeL Cn k ≤ T'.pl.N k ^ ((T'.pl.P k).β / 4)) ∧
      (∀ w ∈ Icc (T.pl.t k) t₁,
        (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
        (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
          StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
          Tower.StageH2 T'.pl k u) →
        (∀ u ∈ Icc (T.pl.t k) w, ∀ v : R2,
        |inner ℝ (Tower.unitVec (T'.pl.xi k u))
        ((fderiv ℝ (T'.pl.uL k u) 0 -
        (T'.conjFactor k u * T'.pl.Omega k u) •
        ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T'.pl.xi k u)))
            (perp (Tower.unitVec (T'.pl.xi k u)))) v)| ≤
        2 * T'.pl.N k ^ (-(1 - 6 * (T'.pl.P k).β) - 5 / 4 * (T'.pl.P k).β) *
            T'.pl.sigmaFlat k * ‖v‖) →
        ∀ ts' ∈ Icc (T.pl.t k) w, ∃ Dk : ℝ → (R2 →L[ℝ] R2), ∃ Ek : ℝ → (R2 →L[ℝ] R2), ∃ trk : ℝ → ℝ,
        (∀ u ∈ Icc (T.pl.t k) ts',
            HasDerivWithinAt (T'.pl.xi k) (-(ContinuousLinearMap.adjoint (Dk u)) (T'.pl.xi k u))
            (Icc (T.pl.t k) ts') u) ∧
        (∀ u ∈ Icc (T.pl.t k) ts', Dk u = (deriv T'.pl.ψ u) • Tower.Jop +
            (trk u) • ContinuousLinearMap.id ℝ R2 +
        (∑ j ∈ Finset.range k, (T'.conjFactor j u * T'.pl.Omega j u) •
        ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T'.pl.xi j u)))
            (perp (Tower.unitVec (T'.pl.xi j u)))) + Ek u) ∧
        (∀ u ∈ Icc (T.pl.t k) ts', ‖Ek u‖ * (ts' - T.pl.t k) ≤ 1 / 2) ∧
        (∀ u ∈ Icc (T.pl.t k) ts', ‖fderiv ℝ (T'.Vlt (k + 1) u) 0 - Dk u -
        (T'.conjFactor k u * T'.pl.Omega k u) •
        ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T'.pl.xi k u)))
            (perp (Tower.unitVec (T'.pl.xi k u)))‖ ≤
        (T'.epsJRing Cε k * T'.pl.sigmaFlat k + 16 * T'.gaugeL Cr k ^ 3 * T'.pl.N k ^
            (-2 + 9 / 4 * (T'.pl.P k).β))) ∧
        (∀ u ∈ Icc (T.pl.t k) ts',
            |inner ℝ (Tower.unitVec (T'.pl.xi k u)) ((fderiv ℝ (T'.Vlt (k + 1) u) 0 - Dk u -
        (T'.conjFactor k u * T'.pl.Omega k u) •
        ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T'.pl.xi k u)))
            (perp (Tower.unitVec (T'.pl.xi k u))))
        (perp (Tower.unitVec (T'.pl.xi k u))))| ≤
        (2 * T'.pl.N k ^ (-(1 - 6 * (T'.pl.P k).β) - 5 / 4 * (T'.pl.P k).β) * T'.pl.sigmaFlat k +
        16 * T'.gaugeL Cr k ^ 3 * T'.pl.N k ^ (-2 + 9 / 4 * (T'.pl.P k).β))) ∧
        (∀ u ∈ Icc (T.pl.t k) ts', trk u = 0)) ∧
      (∀ w ∈ Icc (T.pl.t k) t₁,
        (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
        (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
            StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
            Tower.StageH2 T'.pl k u) →
        T.pl.t k < w → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cr k w →
        ∀ (R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) w)),
            T'.IsKinOnRing (k + 1) w R →
        Layer.sigmaNext κc Pr (T'.pl.P (k + 1)) R (T'.pl.N k) w ≤
            T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) * T'.gaugeL Cr (k + 1)) ∧
      (∀ w ∈ Icc (T.pl.t k) t₁,
        (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
        ∀ s ∈ Icc (T.pl.t k) w, SiteJetBoundsRing T' (T'.epsJRing Cε) 0 s) ∧
      ((T'.pl.P (k + 1)).N ^ (-2 + 2 * T'.betaL (k + 1)) * T'.gaugeL Cn (k + 1) ≤ g.R₀ / 10) ∧
      (∀ w ∈ Icc (T.pl.t k) t₁,
        (∀ u ∈ Icc (T.pl.t k) w, StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T'
            k u ∧ StageCarried Cn T T' k u) →
        (1 ≤ k → (∫ u in T'.pl.tIn 1..w, |(T'.nbg 1 w).mu u|) ≤ 2 * DmuR Cn T' 1 w) ∧
        ∀ m, 2 ≤ m → m ≤ k → (∫ u in T'.pl.tIn m..w, |(T'.nbg m w).mu u -
            (T'.nbg (m - 1) w).mu u|) ≤ 2 * DmuR Cn T' m w) := by
  obtain ⟨-, _, hhalfExc, -, -, hCrCn, -, hCr5, hGb1, -, hthrNcrR, hthrNcrAbsR, -, -, hthrConjR,
      hthrκR, hthrκPR, hslackCn, hslackCεR, -,
    hthrNnrR, hthrNnrAbsR, -, -, -, -, -, -, -, hcoreL0R, hroomR, hL0coreR, hL0roomR, hμthrR, -,
      hthrvlR, hvlCR, hstJR⟩ := id hthr
  subst hpnβ hpnΛ
  have hlamR := hlam pn.aPrev c T' t₁ hrun
  have hrunW : ∀ w ∈ Icc (T.pl.t k) t₁, T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T'
      k c pn.β pn.Λ pn.aPrev w :=
    Tower.isPartialRun_restrict_Icc K hK χ₀ hχ η T T' b k c t₁ hrun hD.state.1.t_mono.monotoneOn
      hD.state.1.t_zero
  have hregW : ∀ w ∈ Icc (T.pl.t k) t₁, T'.RunRegular k w := fun w hw ↦ hreg.mono hw.2
  have hscales := hCH_of_chain_at_aux_scales K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k pn.β
      pn.Λ pn.aPrev hD c T' t₁ hrun
    hlamR.1 hlamR.2.2.2.1
  obtain ⟨ρ, μB, _, hlogN4', hcwtOld, hlen2, hera, _, _, _, hspeed0, hphase0, hψmono, hγ, hlife, -,
      -, hcoreCn, _, hsteer, hcontG, hcontXi, hthrE, hmu_of⟩ :=
    chainAt_binders_of_hyps (hD := hD) (hNR := hNR) (c := c) (T' := T') (t₁ := t₁) (hrun := hrun)
      (hB' := hB') (hreg := hreg)
      (hlam := hlamR) (hpa := hpa)
      (hlogN4T := hlogN4)
      (hlenS := hlenS) (hcoreL0R := hcoreL0R) (hL0coreR := hL0coreR) (hL0roomR := hL0roomR)
      (hμthrR := hμthrR) (hthrvlR := hthrvlR) (hvlCR := hvlCR) (hstJR := hstJR)
  have hψW : ∀ w ∈ Icc (T.pl.t k) t₁, (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
      ∀ v ∈ Icc 0 w, |deriv T'.pl.ψ v| ≤ 1 :=
    fun w hw hcar ↦ psiDot_le_one_of_carried (hD := hD) (c := c) (T' := T') (t₁ := t₁)
      (hrun := hrun) (w := w) (hw := hw)
      (hrate := fun s hs ↦ (hcar s ⟨hs.1, hs.2.le⟩).1.2.1)
  have hposN : ∀ j, 1 ≤ j → 0 < T'.pl.N j := fun j _ ↦
    TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl j
  have hlog2 : ∀ n, 1 ≤ n → n ≤ k → 2 * Real.log (T'.pl.N n) ≤ Real.log (T'.pl.N (n + 1)) :=
    hD.state.1.two_mul_log_N_le_succ hrun.1.pl hlamR.2.1
  have hNsq : ∀ n, 1 ≤ n → n ≤ k → T'.pl.N n ^ 2 ≤ T'.pl.N (n + 1) :=
    hD.state.1.N_sq_le_succ hrun.1.pl hlamR.2.1
  have hNmono : ∀ i j, 1 ≤ i → i ≤ j → j ≤ k + 1 → T'.pl.N i ≤ T'.pl.N j := by
    have hstep : ∀ n, 1 ≤ n → n ≤ k → T'.pl.N n ≤ T'.pl.N (n + 1) := by
      intro n hn1 hnk
      have h4 : 4 ≤ Real.log (T'.pl.N n) := hlogN4' n hn1 (by omega)
      exact (Real.log_le_log_iff (hposN n hn1) (hposN (n + 1) (by omega))).1
          (by linarith [hlog2 n hn1 hnk])
    intro i j hi hij hjk
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_or_ge i (j + 1) with hlt | hge
      · exact (ih (by omega) (by omega)).trans (hstep j (by omega) (by omega))
      · rw [le_antisymm hij hge]
  have heraAll : ∀ m, 1 ≤ m → m ≤ k + 1 → ∀ s ∈ Icc (T.pl.t k) t₁, s - T'.pl.tIn m ≤
      2 * Real.log (T'.pl.N m) := by
    have hE := hCH_of_chain_at_aux_era K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k pn.β pn.Λ
        pn.aPrev hD c T' t₁ hrun
    have hςk : t₁ - T.pl.t k ≤ Real.exp 0.0022 * T.pl.varsigma k := by
      have h0 : 0 ≤ T.pl.varsigma k := by linarith [hrun.2.2.2.1, hera]
      exact hera.trans (le_mul_of_one_le_left h0 (Real.one_le_exp (by norm_num)))
    exact era_le_two_log_ring (hD := hD) (c := c) (T' := T') (t₁ := t₁) (hrun := hrun)
        (hB' := hB') (hlen := hςk)
      (hς := hE.1) (hfree := hE.2.1) (hdur1 := hE.2.2) (hNmono := hNmono) (hlogN4 := hlogN4')
  have htIn_le : ∀ m, 1 ≤ m → m ≤ k + 1 → T'.pl.tIn m ≤ T.pl.t k := fun m _ hmk ↦
    hD.state.1.tIn_le_t hrun.1.pl m hmk
  have hNst : ∀ j, 1 ≤ j → j ≤ k + 1 → NStar (T'.pl.P j).β ≤ T'.pl.N j :=
    hD.nStar_le_N_succ hrun.1.pl hrun.2.1 hlamR.1
  have hCr : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 8 / β + 4 ≤ Cr β := fun β h0 h1 ↦ hD.cg β h0 h1
  have hk : 1 ≤ k := hD.hk
  obtain ⟨hκ, -, _, -, -, -, _, -, -, hlay, -, -, _, _, -, -⟩ :=
    chainR_drive_window_aux_consts (hD := hD) (c := c) (T' := T') (t₁ := t₁) (ts := t₁)
      (hrun := hrun) (hts := ⟨hrun.2.2.2.1, le_rfl⟩)
  have hσ1 : ∀ m, m ≤ k → 1 ≤ T.pl.sigmaFlat m := hD.state.1.one_le_sigmaFlat
  have hslackCnA : ∀ m, 1 ≤ m → m ≤ k + 1 → T'.gaugeL Cn m ≤ T'.pl.N m ^ ((T'.pl.P m).β / 4) :=
    fun m hm hmk ↦ hslackCn T' m hm (hNst m hm hmk)
  have hslackCrA : ∀ m, 1 ≤ m → m ≤ k + 1 → T'.gaugeL Cr m ≤ T'.pl.N m ^ ((T'.pl.P m).β / 4) :=
    fun m hm hmk ↦ (T'.gaugeL_le_gaugeL (m := m) (by omega) (by linarith [hlogN4' m hm hmk])
      (hCrCn _)).trans (hslackCnA m hm hmk)
  have hNpos' : ∀ m, 1 ≤ m → 0 < T.pl.N m := fun m hm ↦ by
    have : T.pl.N m = (T.pl.P m).N := by simp [Tower.TowerData.N, show m ≠ 0 by omega]
    rw [this]; exact Real.exp_pos _
  have hlogMono : ∀ n : ℕ, 1 ≤ n → n ≤ k → Real.log (T.pl.N 1) ≤ Real.log (T.pl.N n) := by
    intro n hn hnk
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0; exact le_rfl
      · have h1 := ih hpos (by omega)
        have h3 := (hD.state.1.S7_gauge n hpos hnk).2.2.2
        have h4 : 0 ≤ Real.log (T.pl.N n) := by
          have := hlogN4 n hpos (by omega); linarith
        linarith
  have hN1k : T'.pl.N 1 ≤ T'.pl.N k := by cas
  have hr0inv : g.r₀⁻¹ ≤ Real.log (T'.pl.N 1) :=
    le_trans (inv_le_one_of_one_le₀ (by linarith [g.four_le_r₀]))
      (by linarith [hlogN4' 1 le_rfl (by omega)])
  have hthrConj : 8 * (T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k +
    T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1) * g.r₀⁻¹ ≤
      1e-11 := hthrConjR T' k hk (hNst k hk (by omega)) (hNst 1 le_rfl (by omega)) hr0inv hN1k
  have hthrκ : 12 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 +
      T'.pl.N k ^ (-2 + 2 * T'.betaL k) * T'.gaugeL Cn k +
    T'.pl.N (k + 1) ^ (-2 + 2 * T'.betaL (k + 1)) * T'.gaugeL Cn (k + 1)) / g.r₀ +
    (T'.pl.base.A0 * (2 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1) +
      T'.pl.N k ^ (-2 + 2 * T'.betaL k) * T'.gaugeL Cn k +
    T'.pl.N (k + 1) ^ (-2 + 2 * T'.betaL (k + 1)) * T'.gaugeL Cn (k + 1)) +
    ∑ i ∈ Finset.Icc 1 k, |CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ 0| *
    Real.log (T'.pl.P i).N ^ |CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ 0| *
      (T'.pl.P i).thetaPark) / b.Gbar0 ≤ 5e-7 := by
    obtain ⟨hsc, -, -, hbase⟩ :=
      TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hrun.1.pl hD.state.1.t_mono
    have hA0 : T'.pl.base.A0 ≤ Real.log (T'.pl.N 1) := by
      rw [hbase, (hsc 1 hk).2.2.2.1]; exact hD.basesmall.2.1
    exact hthrκR T' k hk hNst hNsq hr0inv hA0 hGb1
  have hthrκP : ∀ m, 1 ≤ m → m ≤ k →
      12 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 +
        T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m) / g.r₀ +
      (T'.pl.base.A0 * (2 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1) +
        T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m) +
      ∑ i ∈ Finset.Icc 1 k, |CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ 0| *
      Real.log (T'.pl.P i).N ^ |CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ 0| *
        (T'.pl.P i).thetaPark) / b.Gbar0 ≤ 5e-7 := by
    intro m hm hmk
    obtain ⟨hsc, -, -, hbase⟩ :=
      TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hrun.1.pl hD.state.1.t_mono
    have hA0 : T'.pl.base.A0 ≤ Real.log (T'.pl.N 1) := by
      rw [hbase, (hsc 1 hk).2.2.2.1]; exact hD.basesmall.2.1
    exact hthrκPR T' k m hm hmk hNst hNsq hr0inv hA0 hGb1
  have hthrNcr : NcrNthrRingOf g K hK Pr (T'.pl.P k).β (Cr (T'.pl.P k).β) χ₀ hχ ≤ T'.pl.N k :=
    hthrNcrR T' k hk (hNst k hk (by omega))
  have hσk1 : 1 ≤ T'.pl.sigmaFlat k := by cas
  have hthrNcrAbs : NcrCRingOf g K hK Pr (T'.pl.P k).β (Cr (T'.pl.P k).β) χ₀ hχ *
    Real.log (T'.pl.N k) ^ NcrCRingOf g K hK Pr (T'.pl.P k).β (Cr (T'.pl.P k).β) χ₀ hχ *
    (3.4 * T'.pl.sigmaFlat k * T'.pl.N k ^ (-1 + 4 * (T'.pl.P k).β) +
    T'.pl.N k ^ (T'.pl.P k).β * (T'.pl.P k).gauge (max (Cr (T'.pl.P k).β) 0) *
    (T'.pl.N k ^ (-1 + 2 * (T'.pl.P k).β) + T'.pl.N k ^ (-1 + 9 / 4 * (T'.pl.P k).β))) ≤
    T'.pl.N k ^ (-(3 * (T'.pl.P k).β / 2)) * T'.gaugeL Cε k * T'.pl.sigmaFlat k * T'.pl.N k ^
      (-(1 / 2 : ℝ)) ∧
    T'.gaugeL En k ≤ T'.pl.N k ^ ((T'.pl.P k).β / 4) :=
      hthrNcrAbsR T' k hk (hNst k hk (by omega)) hσk1
  have hthrNnr : NnrNthrRingOf g K hK Pr (T'.pl.P k).β (Cr (T'.pl.P k).β) χ₀ hχ ≤ T'.pl.N k :=
    hthrNnrR T' k hk (hNst k hk (by omega))
  have hthrNnrAbs : NnrCRingOf g K hK Pr (T'.pl.P k).β (Cr (T'.pl.P k).β) χ₀ hχ *
    Real.log (T'.pl.N k) ^ NnrCRingOf g K hK Pr (T'.pl.P k).β (Cr (T'.pl.P k).β) χ₀ hχ *
    (3.4 * T'.pl.sigmaFlat k * T'.pl.N k ^ (-1 + 4 * (T'.pl.P k).β) +
    T'.pl.N k ^ (T'.pl.P k).β * (T'.pl.P k).gauge (max (Cr (T'.pl.P k).β) 0) *
    (T'.pl.N k ^ (-1 + 2 * (T'.pl.P k).β) + T'.pl.N k ^ (-1 + 9 / 4 * (T'.pl.P k).β))) ≤
    T'.epsJRing Cε k * T'.pl.N k ^ (-(1 - 6 * (T'.pl.P k).β)) * T'.pl.sigmaFlat k ∧
    T'.gaugeL En k ≤ T'.pl.N k ^ ((T'.pl.P k).β / 4) :=
      hthrNnrAbsR T' k hk (hNst k hk (by omega)) hσk1
  have hslackCε : T'.gaugeL Cε k ≤ T'.pl.N k ^ ((T'.pl.P k).β / 4) :=
    hslackCεR T' k hk (hNst k hk (by omega))
  have hslackCnk : T'.gaugeL Cn k ≤ T'.pl.N k ^ ((T'.pl.P k).β / 4) :=
    hslackCn T' k hk (hNst k hk (by omega))
  have hT12_of : ∀ w ∈ Icc (T.pl.t k) t₁,
      (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
      (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
        StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
        Tower.StageH2 T'.pl k u) →
      (∀ u ∈ Icc (T.pl.t k) w, ∀ v : R2,
      |inner ℝ (Tower.unitVec (T'.pl.xi k u))
      ((fderiv ℝ (T'.pl.uL k u) 0 -
      (T'.conjFactor k u * T'.pl.Omega k u) •
      ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T'.pl.xi k u)))
          (perp (Tower.unitVec (T'.pl.xi k u)))) v)| ≤
      2 * T'.pl.N k ^ (-(1 - 6 * (T'.pl.P k).β) - 5 / 4 * (T'.pl.P k).β) *
          T'.pl.sigmaFlat k * ‖v‖) →
      ∀ ts' ∈ Icc (T.pl.t k) w, ∃ Dk : ℝ → (R2 →L[ℝ] R2), ∃ Ek : ℝ → (R2 →L[ℝ] R2), ∃ trk : ℝ → ℝ,
      (∀ u ∈ Icc (T.pl.t k) ts',
          HasDerivWithinAt (T'.pl.xi k) (-(ContinuousLinearMap.adjoint (Dk u)) (T'.pl.xi k u))
          (Icc (T.pl.t k) ts') u) ∧
      (∀ u ∈ Icc (T.pl.t k) ts', Dk u = (deriv T'.pl.ψ u) • Tower.Jop +
          (trk u) • ContinuousLinearMap.id ℝ R2 +
      (∑ j ∈ Finset.range k, (T'.conjFactor j u * T'.pl.Omega j u) •
      ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T'.pl.xi j u)))
          (perp (Tower.unitVec (T'.pl.xi j u)))) + Ek u) ∧
      (∀ u ∈ Icc (T.pl.t k) ts', ‖Ek u‖ * (ts' - T.pl.t k) ≤ 1 / 2) ∧
      (∀ u ∈ Icc (T.pl.t k) ts', ‖fderiv ℝ (T'.Vlt (k + 1) u) 0 - Dk u -
      (T'.conjFactor k u * T'.pl.Omega k u) •
      ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T'.pl.xi k u)))
          (perp (Tower.unitVec (T'.pl.xi k u)))‖ ≤
      (T'.epsJRing Cε k * T'.pl.sigmaFlat k + 16 * T'.gaugeL Cr k ^ 3 * T'.pl.N k ^
          (-2 + 9 / 4 * (T'.pl.P k).β))) ∧
      (∀ u ∈ Icc (T.pl.t k) ts',
          |inner ℝ (Tower.unitVec (T'.pl.xi k u)) ((fderiv ℝ (T'.Vlt (k + 1) u) 0 - Dk u -
      (T'.conjFactor k u * T'.pl.Omega k u) •
      ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T'.pl.xi k u)))
          (perp (Tower.unitVec (T'.pl.xi k u))))
      (perp (Tower.unitVec (T'.pl.xi k u))))| ≤
      (2 * T'.pl.N k ^ (-(1 - 6 * (T'.pl.P k).β) - 5 / 4 * (T'.pl.P k).β) * T'.pl.sigmaFlat k +
      16 * T'.gaugeL Cr k ^ 3 * T'.pl.N k ^ (-2 + 9 / 4 * (T'.pl.P k).β))) ∧
      (∀ u ∈ Icc (T.pl.t k) ts', trk u = 0) := by
    intro w hw hcar hrows hnr ts' hts'
    obtain ⟨hκ0, -, -, -, -, -, -, htInk, htkm1, hlay, hσsum, -, -, _, hεJ, -⟩ :=
      chainR_drive_window_aux_consts (hD := hD) (c := c) (T' := T') (t₁ := t₁) (ts := w)
        (hrun := hrun) (hts := hw)
    have hpde : T'.StagePDEAtRing Cr k w := ((hrows w ⟨hw.1, le_rfl⟩).1 k hk le_rfl).1
    obtain ⟨Rk, hKk, -, Kck, hReck, -, -⟩ := hpde
    have hwf : (T'.nbg k w).WellFormed := hReck.wf
    have htInlt : T'.pl.tIn k < T.pl.t k := by rw [htInk]; exact htkm1
    have hposNk : 0 < T'.pl.N k := hposN k hk
    have hOB := olderBackground_C2_along_run_of_rows (hD := hD) (hNR := hNR) (c := c) (T' := T')
        (t₁ := w) (hrun := hrunW w hw) (hB' := hB')
      (hreg := hregW w hw) (hcar := hcar) (hpre := fun s hs ↦ ⟨(hrows s hs).1, (hrows s hs).2.1⟩)
        (hlam := hlamR) (hlogN4 := hlogN4')
    have hG0 : 0 ≤ T'.gaugeL Cr k := by
      have hNm : T'.pl.N k = (T'.pl.P k).N := by simp [Tower.TowerData.N, show k ≠ 0 by omega]
      have hL : 0 ≤ Real.log (T'.pl.P k).N := by
        rw [← hNm]; exact (show (0 : ℝ) ≤ 4 by norm_num).trans (hlogN4' k hk (by omega))
      change 0 ≤ Real.log (T'.pl.P k).N ^ Cr (T'.pl.P k).β
      exact Real.rpow_nonneg hL _
    have hschedS := schedule_sizes_ring (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) T Cn k hD.state
    obtain ⟨-, hς2, -⟩ := hschedS.2.2.2.2.2.2.2.2.2.2 k hk le_rfl
    have hlen : w - T.pl.t k ≤ T.pl.varsigma k := by linarith [hw.2, hera]
    have hlen0 : 0 ≤ w - T.pl.t k := sub_nonneg.2 hw.1
    have hς0 : 0 ≤ T.pl.varsigma k := hlen0.trans hlen
    have hς12 : T.pl.varsigma k ≤ 1.2 :=
      (le_mul_of_one_le_left hς0 (hσ1 (k - 1) (by omega))).trans hς2
    have hlen12 : w - T.pl.t k ≤ 1.2 := hlen.trans hς12
    obtain ⟨hradk, hoffk, hSdk⟩ :=
      hCH_of_chain_at_aux_T12arith (T'.pl.N k) (T'.pl.P k).β (T'.gaugeL Cr k) (T'.gaugeL Cn k)
      (w - T.pl.t k) hposNk (hlogN4' k hk (by omega)) (T'.pl.P k).β_pos (T'.pl.P k).β_le hG0
        (hslackCrA k hk (by omega))
      (hslackCnA k hk (by omega)) hlen0 hlen12
    have hdist0 : ∀ u ∈ Icc (T.pl.t k) w, ‖T'.nodeRel k u‖ ≤
        T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k :=
      fun u hu ↦ ((hcar w ⟨hw.1, le_rfl⟩).2.1 k hk le_rfl).dist u
        ⟨(htIn_le k hk (by omega)).trans hu.1, hu.2⟩
    have hdistk : ∀ u ∈ Icc (T.pl.t k) w, ‖T'.nodeRel k u‖ ≤
        T'.pl.N k ^ (-2 + 9 / 4 * (T'.pl.P k).β) :=
      fun u hu ↦ (hdist0 u hu).trans hradk
    have hC2 := chainAt_binders_of_hyps_aux_segmentC2 Cr T' k (T.pl.t k) w
      (fun u hu ↦ hOB k hk (by omega) (fun h ↦ absurd h (by omega)) u
        ⟨(htIn_le k hk (by omega)).trans hu.1, hu.2⟩)
      (fun u hu ↦ (hdistk u hu).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg hposNk.le _) (by norm_num)))
    have hσnn : ∀ j, 0 ≤ T'.pl.sigmaFlat j := fun j ↦ Real.sqrt_nonneg _
    have hsumσ : ∑ j ∈ Finset.range k, T'.pl.sigmaFlat j ≤
        (1 + 1.1e-5) * T'.pl.sigmaFlat (k - 1) := by
      have : Finset.range k = Finset.range (k - 1 + 1) := by rw [Nat.sub_add_cancel hk]
      rw [this, Finset.sum_range_succ]; linarith
    have hσk1 : T'.pl.sigmaFlat (k - 1) = T.pl.sigmaFlat (k - 1) :=
      (hlay (k - 1) (by omega)).2.2.2.1
    have hσk1nn : 0 ≤ T.pl.sigmaFlat (k - 1) := Real.sqrt_nonneg _
    have hsched : (∑ j ∈ Finset.range k, T'.epsJRing Cε j * T'.pl.sigmaFlat j) *
        (w - T.pl.t k) ≤ 1 / 4 := by
      have hsum : ∑ j ∈ Finset.range k, T'.epsJRing Cε j * T'.pl.sigmaFlat j ≤
          2.7e-8 * ((1 + 1.1e-5) * T.pl.sigmaFlat (k - 1)) := by
        calc ∑ j ∈ Finset.range k, T'.epsJRing Cε j * T'.pl.sigmaFlat j
            ≤ ∑ j ∈ Finset.range k, 2.7e-8 * T'.pl.sigmaFlat j :=
              Finset.sum_le_sum fun j hj ↦
                mul_le_mul_of_nonneg_right (hεJ j (Finset.mem_range.1 hj)).2 (hσnn j)
          _ = 2.7e-8 * ∑ j ∈ Finset.range k, T'.pl.sigmaFlat j := by rw [Finset.mul_sum]
          _ ≤ 2.7e-8 * ((1 + 1.1e-5) * T.pl.sigmaFlat (k - 1)) := by linarith
      calc (∑ j ∈ Finset.range k, T'.epsJRing Cε j * T'.pl.sigmaFlat j) * (w - T.pl.t k)
          ≤ (2.7e-8 * ((1 + 1.1e-5) * T.pl.sigmaFlat (k - 1))) * T.pl.varsigma k :=
            mul_le_mul hsum hlen hlen0 (by positivity)
        _ = 2.7e-8 * (1 + 1.1e-5) * (T.pl.sigmaFlat (k - 1) * T.pl.varsigma k) := by ring
        _ ≤ 2.7e-8 * (1 + 1.1e-5) * 1.2 := mul_le_mul_of_nonneg_left hς2 (by norm_num)
        _ ≤ 1 / 4 := by norm_num
    have hoff : ∀ u ∈ Icc (T.pl.t k) w, 8 * T'.gaugeL Cr k ^ 3 * ‖T'.nodeRel k u‖ *
        (w - T.pl.t k) ≤ 1 / 4 :=
      fun u hu ↦ hoffk _ (norm_nonneg _) (hdist0 u hu)
    obtain ⟨Dk, Ek, trk, h1, h2, h3, h4, h5, h6⟩ :=
      chainAt_binders_of_hyps_aux_T12 Cε T T' k hk w htInlt Rk hKk hwf
      (fun u hu ↦ (hrows u hu).2.2.1) (fun u hu ↦ hsteer u ⟨hu.1, hu.2.trans hw.2⟩) hnr
        (8 * T'.gaugeL Cr k ^ 3) hC2 hsched hoff ts' hts'
    have hSd : ∀ u ∈ Icc (T.pl.t k) ts', 8 * T'.gaugeL Cr k ^ 3 * ‖T'.nodeRel k u‖ ≤
        16 * T'.gaugeL Cr k ^ 3 * T'.pl.N k ^ (-2 + 9 / 4 * (T'.pl.P k).β) :=
      fun u hu ↦ hSdk _ (norm_nonneg _) (hdistk u ⟨hu.1, hu.2.trans hts'.2⟩)
    exact ⟨Dk, Ek, trk, h1, h2, h3, fun u hu ↦ (h4 u hu).trans (add_le_add le_rfl (hSd u hu)),
      fun u hu ↦ (h5 u hu).trans (add_le_add le_rfl (hSd u hu)), h6⟩
  have hσw_of : ∀ w ∈ Icc (T.pl.t k) t₁,
      (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
      (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
        StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
        Tower.StageH2 T'.pl k u) →
      T.pl.t k < w → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cr k w →
      ∀ (R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) w)),
        T'.IsKinOnRing (k + 1) w R →
        Layer.sigmaNext κc Pr (T'.pl.P (k + 1)) R (T'.pl.N k) w ≤
          T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) * T'.gaugeL Cr (k + 1) := by
    intro w hw _ _ _ hp49 R hR
    have hψpin : T'.pl.psi0 (k + 1) = T.pl.steerSched (k + 1) * pn.aPrev ^ (-(1 / 3 : ℝ)) := by
      change (T'.pl.P (k + 1)).psi0 = _
      unfold LayerParams.psi0
      rw [hrun.2.2.1, hrun.2.2.2.2.2.2.2.1]
    have hβ0 := (T'.pl.P (k + 1)).β_pos
    have hβ1 := (T'.pl.P (k + 1)).β_le
    have hNk1 : T'.pl.N (k + 1) = (T'.pl.P (k + 1)).N := by simp [Tower.TowerData.N]
    have hψ : 10 / (T'.pl.P (k + 1)).psi0 ≤ T'.gaugeL (fun β ↦ Cr β - 1) (k + 1) :=
      psi0_next_facts_exp (hD := hD) (T' := T') (hlam := hlamR) (hpa := hpa)
        (hψpin := hψpin) (e := Cr (T'.pl.P (k + 1)).β - 1)
        (he := le_sub_iff_add_le.2 (by convert hCr5 _ hβ0 hβ1 using 1; ring))
    obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hrun.1.pl
        hD.state.1.t_mono
    have hN1e : T'.pl.N 1 = T.pl.N 1 := (hsc 1 hk).2.2.2.1
    obtain ⟨hκ2, hN6⟩ := hCH_of_chain_at_aux_sigwArith κc T.pl.base.A0 (Real.log (T.pl.N 1))
        (Real.log (T'.pl.N (k + 1)))
      (T'.pl.N (k + 1)) (Real.log (T.pl.N k)) hD.kpos T.pl.base.A0_ge hD.basesmall.2.2.1
      ((show (0 : ℝ) ≤ 4 by norm_num).trans (hlogN4 1 le_rfl hk))
      (by rw [← hN1e]; exact Real.log_le_log (hposN 1 le_rfl)
           (hNmono 1 (k + 1) le_rfl (by omega) le_rfl))
      (hposN (k + 1) (by omega)) (by rw [hNk1]; exact hlamR.2.1) (hlogN4 k hk le_rfl)
    exact chainAt_binders_of_hyps_aux_sigmaNext K hK χ₀ hχ η b Cr T T' k c pn.β pn.Λ pn.aPrev w
        (hrunW w hw) hCr5 hN6 hψ hκ2 hp49.1 R hR
  have hbase0_of : ∀ w ∈ Icc (T.pl.t k) t₁,
    (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
    ∀ s ∈ Icc (T.pl.t k) w, SiteJetBoundsRing T' (T'.epsJRing Cε) 0 s := by
    intro w hw hcar s hs
    have hcs := hcar s hs
    have ht00' : T'.pl.t 0 = 0 := by
      rw [(hrun.1.pl.times 0 (Nat.zero_le _)).1]; exact hD.state.1.t_zero
    have ht0k : 0 ≤ T.pl.t k := by
      rw [← hD.state.1.t_zero]
      exact hD.state.1.t_mono.monotoneOn (show (0 : ℕ) ∈ {i : ℕ | i ≤ k} from show 0 ≤
          k from Nat.zero_le _)
        (show k ∈ {i : ℕ | i ≤ k} from show k ≤ k from le_rfl) (Nat.zero_le _)
    have hs0 : 0 ≤ s := ht0k.trans hs.1
    have hst₁ : s ≤ t₁ := hs.2.trans hw.2
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsmooth, -, -, -, -, -, -, -⟩ := id hrun
    have hψc : ContinuousOn T'.pl.ψ (Icc 0 s) :=
      hsmooth.continuousOn.mono (Icc_subset_Icc le_rfl hst₁)
    have hshear : |T'.pl.Om0 s| ≤ 3.3 * Real.sqrt (κc * T'.pl.base.A0) :=
      pdeR_row4_interval_form_s_cyl_6_aux_Om0 Cn T T' k hk hrun.1.pl hD.state.1
        (fun u hu ↦ (hcar u hu).1.1) s hs
    have hxc : ContDiffOn ℝ 1 T'.xc (Icc 0 s) :=
      (hreg.site.of_le (by exact_mod_cast le_top)).mono (Icc_subset_Icc le_rfl hst₁)
    have hdtot : T'.dTot 0 s ≤ T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 :=
      hcs.2.2.2.2.2.2.1
    have hNst1 := hNst 1 le_rfl (by omega)
    have hcore : T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 ≤
        min (b.ell0 / 4) (g.R₀ / 2) := by
      linarith
    have hroom : 8 * (1 + T'.pl.base.N0 ^ 2 + g.r₀⁻¹ ^ 2) * T'.gaugeL Cn 1 ≤ T'.gaugeL Cε 1 := by
      obtain ⟨hsc, -, -, hbase⟩ :=
        TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hrun.1.pl hD.state.1.t_mono
      have hN0 : T'.pl.base.N0 ≤ Real.log (T'.pl.N 1) := by
        rw [hbase, (hsc 1 hk).2.2.2.1]; exact hD.basesmall.1
      exact hroomR T' hNst1 hN0 hr0inv
    have hnode0 : ‖T'.nodeRel 0 s‖ ≤ 2 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1) := by
      have h := hcs.2.2.2.2.1.dist s ⟨hs0, le_rfl⟩; linarith
    have hconj : Real.exp (-1e-7) ≤ T'.conjFactor 0 s ∧ T'.conjFactor 0 s ≤ Real.exp 1e-7 := by
      have hxcD : ‖T'.xc s‖ ≤ T'.dTot 0 s := (site_within_dTot T' s hs0 hB'.xc_zero hxc).1
      have htIn0 : T'.pl.tIn 0 = 0 := by
        change T'.pl.t (0 - 1) = 0; rw [show (0 : ℕ) - 1 = 0 from rfl]; exact ht00'
      have hr := g.r₀_pos
      have hcf : T'.conjFactor 0 s = 1 + (T'.node 0 s) 1 / g.r₀ := by
        unfold TowerData.conjFactor RingGeom.rad Ring3D.rr
        rw [htIn0, hB'.node_zero]
        have : (0 : R2) 1 = 0 := rfl
        rw [this, add_zero]; field_simp
      set D := T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1
      have hn : |(T'.node 0 s) 1| ≤ 3 * D := by
        have h1 : |(T'.node 0 s) 1| ≤ ‖T'.node 0 s‖ := by
          have h := PiLp.norm_apply_le (T'.node 0 s) 1; rwa [Real.norm_eq_abs] at h
        have h2 : T'.node 0 s = T'.nodeRel 0 s + T'.xc s := by unfold TowerData.nodeRel; abel
        have h3 : ‖T'.node 0 s‖ ≤ ‖T'.nodeRel 0 s‖ + ‖T'.xc s‖ := by rw [h2]; exact norm_add_le _ _
        linarith [hnode0, hxcD, hdtot]
      have hGk0 : 0 ≤ T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k := by
        have hN4 := hlogN4' k hk (by omega)
        have hNk : T'.pl.N k = (T'.pl.P k).N := by simp [Tower.TowerData.N, show k ≠ 0 by omega]
        have hg : 0 ≤ T'.gaugeL Cn k := by
          unfold TowerData.gaugeL Layer.LayerParams.gauge; rw [← hNk]; exact Real.rpow_nonneg
              (by linarith) _
        exact mul_nonneg (Real.rpow_nonneg (hposN k hk).le _) hg
      rw [hcf]
      exact hCH_of_chain_at_aux_conjArith g.r₀ ((T'.node 0 s) 1) D _ hr hn hGk0 hthrConj
    exact base_siteJets_along_run Cn Cε b T' hB' s hs0 hψc hshear hB'.node_zero hxc hdtot hcore
        hroom hconj hnode0
  have habsNew : (T'.pl.P (k + 1)).N ^ (-2 + 2 * T'.betaL (k + 1)) * T'.gaugeL Cn (k + 1) ≤
      g.R₀ / 10 := by
    have h := hscales.2
    have hNk1 : T'.pl.N (k + 1) = (T'.pl.P (k + 1)).N := by simp [Tower.TowerData.N]
    rw [hNk1] at h; linarith [g.R₀_pos]
  have hmuDiff_of : ∀ w ∈ Icc (T.pl.t k) t₁,
    (∀ u ∈ Icc (T.pl.t k) w, StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k
      u ∧ StageCarried Cn T T' k u) →
    (1 ≤ k → (∫ u in T'.pl.tIn 1..w, |(T'.nbg 1 w).mu u|) ≤ 2 * DmuR Cn T' 1 w) ∧
    ∀ m, 2 ≤ m → m ≤ k → (∫ u in T'.pl.tIn m..w, |(T'.nbg m w).mu u - (T'.nbg (m - 1) w).mu u|) ≤
      2 * DmuR Cn T' m w := by
    intro w hw hrecw
    obtain ⟨-, -, -, _, -⟩ := id hrun
    have hrunw : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β
        pn.Λ pn.aPrev w :=
      Tower.isPartialRun_restrict_Icc K hK χ₀ hχ η T T' b k c t₁ hrun
        hD.state.1.t_mono.monotoneOn hD.state.1.t_zero w hw
    have hregw : T'.RunRegular k w := hreg.mono hw.2
    have hψw : ∀ v ∈ Icc 0 w, |deriv T'.pl.ψ v| ≤ 1 := hψW w hw (fun s hs ↦ (hrecw s hs).2)
    have hgap : ∀ m, 1 ≤ m → m ≤ k → T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m ≤
        T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β) := by
      intro m h1 hmk
      have hNm : T'.pl.N m = (T'.pl.P m).N := by simp [Tower.TowerData.N, show m ≠ 0 by omega]
      have hNpos : 0 < T'.pl.N m := by rw [hNm]; unfold Layer.LayerParams.N; exact Real.exp_pos _
      have hsl := hslackCn T' m h1 (hNst m h1 (by omega))
      have hβ : T'.betaL m = (T'.pl.P m).β := rfl
      calc T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m
          ≤ T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.pl.N m ^ ((T'.pl.P m).β / 4) :=
            mul_le_mul_of_nonneg_left hsl (Real.rpow_nonneg hNpos.le _)
        _ = T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β) := by
          rw [← Real.rpow_add hNpos, hβ]; congr 1; ring
    have hP1 : ∀ m, 1 ≤ m → m ≤ k → 1 ≤ T'.gaugeL Cr m ∧ T'.gaugeL Cr m ≤ T'.gaugeL Cn m := by
      intro m h1 hmk
      have hNm : T'.pl.N m = (T'.pl.P m).N := by simp [Tower.TowerData.N, show m ≠ 0 by omega]
      have hL : 1 ≤ Real.log (T'.pl.P m).N := by rw [← hNm]; linarith [hlogN4' m h1 (by omega)]
      have hβ0 : 0 < (T'.pl.P m).β := (T'.pl.P m).β_pos
      have hβ1 : (T'.pl.P m).β ≤ 1 / 80 := (T'.pl.P m).β_le
      have hCr0 : 0 ≤ Cr (T'.pl.P m).β := by
        have h := hCr _ hβ0 hβ1; have : 0 < 8 / (T'.pl.P m).β := by positivity
        linarith
      refine ⟨?_, ?_⟩
      · change 1 ≤ Real.log (T'.pl.P m).N ^ Cr (T'.pl.P m).β
        exact Real.one_le_rpow hL hCr0
      · change Real.log (T'.pl.P m).N ^ Cr (T'.pl.P m).β ≤ Real.log (T'.pl.P m).N ^ Cn (T'.pl.P m).β
        exact Real.rpow_le_rpow_of_exponent_le hL (hCrCn _)
    have hage : ∀ m, 2 ≤ m → m ≤ k → w - T'.pl.tIn m ≤ 2.4 / T'.pl.sigmaFlat (m - 2) := by
      intro m hm2 hmk
      have h := (sigma_life_le (hD := hD) (c := c) (T' := T') (t₁ := t₁)
          (hrun := hrun) (hlenS := hlenS)) m hm2 (by omega) w hw
      rw [(hlay (m - 2) (by omega)).2.2.2.1]; exact h
    have hera1 : w ≤ 2 * Real.log (T'.pl.N 1) := by
      have h := heraAll 1 le_rfl (by omega) w hw
      have htIn1 : T'.pl.tIn 1 = 0 := by
        change T'.pl.t (1 - 1) = 0; rw [Nat.sub_self, (hrun.1.pl.times 0 (Nat.zero_le _)).1];
            exact hD.state.1.t_zero
      rw [htIn1, sub_zero] at h; exact h
    have hcore0 : T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 ≤ g.R₀ / 20 := hscales.1
    have H := mu_diff_along (hD := hD) (c := c) (T' := T') (t₁ := w) (hrun := hrunw) (hB' := hB')
        (hreg := hregw) (hrec := hrecw)
      (hC2 := fun m h1 h2 u hu x hx ↦
        (olderBackground_C2_along_run_of_rows (hD := hD) (hNR := hNR) (c := c) (T' := T') (t₁ := w)
        (hrun := hrunw) (hB' := hB') (hreg := hregw) (hcar := fun s hs ↦ (hrecw s hs).2)
        (hpre := fun s hs ↦ ⟨(hrecw s hs).1.2.2.1, (hrecw s hs).1.2.2.2.1⟩)
        (hlam := hlamR) (hlogN4 := hlogN4')) m h1 (by omega) (fun h ↦
          absurd h (by omega)) u hu x hx)
      (hψdot := hψw) (hthrvlR := hthrvlR) (hvlCR := hvlCR) (hgap := hgap) (hP1 := hP1)
        (hage := hage) (hera1 := hera1)
      (hcore0 := hcore0)
    refine ⟨fun hk1 ↦ ?_, fun m hm2 hmk ↦ ?_⟩
    · have h := H.2 hk1 w ⟨hw.1, le_rfl⟩
      unfold DmuR; rw [ite_eq_left (le_refl 1)]; exact h
    · have h := H.1 m hm2 hmk w ⟨hw.1, le_rfl⟩
      unfold DmuR; rw [ite_eq_right (by omega)]; exact h
  exact ⟨hthrConj, hthrκ, hthrκP, hthrNcr, hthrNcrAbs, hthrNnr, hthrNnrAbs, hslackCε, hslackCnk,
      hT12_of, hσw_of, hbase0_of, habsNew, hmuDiff_of⟩

omit hη hηb hpns hlamP in
/-- The chain step hypothesis of the stage family, from the ring Theorem H: for a regular partial
run inside the horizon whose records and carried bounds hold before a time `ts`, the records hold at
`ts` together with the layer proposition, the growth bounds, the stage window, the buoyancy bound
`|κ_C/(κ_c conjFactor) - 1| ≤ 10⁻⁶`, the gain clause, and the carried bounds a little beyond
`ts`. -/
theorem hCH_of_chain_at :
    ∀ (T' : TowerData g κc Pr) (t₁ : ℝ),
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
          GwClause T T' k pn.Λ s) := by
  obtain ⟨-, henf, -, -, -, hCrCn, -, -, -, hthrCn, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, hμthrP, hthrvlR,
    hvlCR⟩ := id hthr
  intro T' t₁ hrun hB' hreg hlenS ts hts hamanI helapsed hov hweak
  subst hpnβ hpnΛ
  obtain ⟨ρ, μB, LO, LI, hlamR, hcwtOld, hlen2, hlogN4', hhalfR, hCr, hpark, hρ, hf1, hL0core,
      hL0room, hexc_of, hclock_of, hLO0, hLI0, hLO, hLI, hΩolder_of, hΛk_of, hSt, hSn, hvlip_of,
      hxiT_of, hT3_of, hstretch_of, hψmono, hera, hfanAng_of, hsteer, hcontG, hcontXi, hmu_of,
      hthrE, hspeed0, hhalfExcR, hphase0, hγ, hlife, hcoreCn, hstJ⟩ :=
    hCH_of_chain_at_aux_feedA K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b T k pn.β
      pn.Λ hD hNR hlam CM hthr hhalf hlogN4 hR pn rfl rfl hpa c T' t₁
      hrun hB' hreg hlenS
  obtain ⟨hhess1_of, hhess_of, hhessC_of, hhessPar_of⟩ :=
    hCH_of_chain_at_aux_feedB K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b T k pn.β
      pn.Λ hD hNR hlam CM hthr hlogN4 hR pn rfl rfl hpa c T' t₁
      hrun hB' hreg hlenS
  obtain ⟨hthrConj, hthrκ, hthrκP, hthrNcr, hthrNcrAbs, hthrNnr, hthrNnrAbs, hslackCε, hslackCnk,
      hT12_of, hσw_of, hbase0_of, habsNew, hmuDiff_of⟩ :=
    hCH_of_chain_at_aux_feedC K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b T k pn.β
      pn.Λ hD hNR hlam CM hthr hlogN4 hR pn rfl rfl hpa c T' t₁
      hrun hB' hreg hlenS
  obtain ⟨hthrM, hthrM', hlinH2R, hoffH2, hoffAng⟩ :=
    hCH_of_chain_at_aux_feedTs K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b T k pn.β
      pn.Λ hD hNR hlam CM hthr hlogN4 hR pn rfl rfl hpa c T' t₁
      hrun hB' hreg hlenS ts hts hamanI
  exact theoremHR_chain_at (hchain :=
      { hD, hNR, hrun, hB', hreg, hlam := hlamR, hpa, hcwtOld, hlen := hlen2,
         hgrowOf := (hGF T' t₁ hrun hB' hreg hlenS).2.2.2.1,
        hgrowOfCn := (hGF T' t₁ hrun hB' hreg hlenS).2.2.2.2.1, hmuS_of :=
          (hGF T' t₁ hrun hB' hreg hlenS).2.2.2.2.2,
        hH1strict_of := (hGF T' t₁ hrun hB' hreg hlenS).1, hGexp_of :=
          (hGF T' t₁ hrun hB' hreg hlenS).2.1,
        hcapG_of := (hGF T' t₁ hrun hB' hreg hlenS).2.2.1, hhalf := hhalfR, hhalfExc :=
          hhalfExcR, henf, hthrEn, hthrCd, hlogN4 := hlogN4', hCrCn,
        hCr, hthrCn, hR := hR pn.aPrev c T' t₁ hrun hB' hreg hlamR hlenS, hρ, hf1, hL0core, hL0room,
            hexc_of, hclock_of, hLO0, hLI0, hLO, hLI,
        hΩolder_of, hΛk_of, hSt, hSn, hvlip_of, hxiT_of, hT12_of, hT3_of, hstretch_of, hψmono, hγ,
            hlife, hthrvlR, hvlCR, hcoreCn, hstJ, hera,
        hfanAng_of, hsteer, hcontG, hcontXi, hhess1_of, hmu_of, hthrE, hthrM', hthrConj, hthrκ,
            hthrκP, hμthrP, hthrNcr, hthrNcrAbs, hthrNnr,
        hthrNnrAbs, hslackCε, hslackCn := hslackCnk, hσw_of, hspeed0, hphase0, hbase0_of, habsNew,
            hmuDiff_of, hhess_of, hhessC_of, hhessPar_of })
    (htime := ⟨hthrM, hlinH2R, hoffH2, hoffAng⟩) (c := c) (T' := T') (t₁ := t₁) (ts := ts)
            (hts := hts) (helapsed := helapsed) (hov := hov) (haman := hamanI)
    (hpark := hpark) (ρ := ρ) (LO := LO) (LI := LI) (μB := μB) (hweak := hweak)

omit hη hηb hpns hlamP in
/-- The bootstrap hypothesis of the stage family: a full regular stage run inside the horizon has
the stage records, carried bounds and `|κ_C| ≤ 2κ_c` at every time of the stage. -/
private theorem hBOOT_of_bootstrap :
    ∀ (T' : TowerData g κc Pr), T.IsStageRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β
      pn.Λ pn.aPrev → T'.BaseOKRing Cn b →
      T'.RunRegular k (T'.pl.t (k + 1)) →
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev
      (T'.pl.t (k + 1)) →
      T'.pl.t (k + 1) ≤ T.pl.t k + (1.09 / T.pl.sigmaFlat (k - 1) +
        3.75 / (T.pl.steerSched (k + 1) *
          (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ))) →
      ∀ s ∈ Icc (T.pl.t k) (T'.pl.t (k + 1)),
        StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k s ∧
        StageCarried Cn T T' k s ∧
          (T.pl.t k < s → ∀ t ∈ Icc (T.pl.t k) s, |(T'.nbg (k + 1) s).kappaC t| ≤ 2 * κc) := by
  obtain ⟨-, henf, -, -, -, hCrCn, -, -, -, hthrCn, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, hμthrP, hthrvlR,
    hvlCR⟩ := id hthr
  intro T' hsrun hB' hreg₀ hrun₀ hlenS₀
  subst hpnβ hpnΛ
  obtain ⟨t₁, ht₁⟩ : ∃ t₁ : ℝ, t₁ = T'.pl.t (k + 1) := ⟨_, rfl⟩
  rw [← ht₁] at hreg₀ hrun₀ hlenS₀
  have hamanI : T'.pl.manStart (k + 1) ≤ t₁ → pn.aPrev = T'.pl.frakAman k := fun _ ↦ hsrun.aman
  obtain ⟨ρ, μB, LO, LI, hlamR, hcwtOld, hlen2, hlogN4', hhalfR, hCr, _, hρ, hf1, hL0core, hL0room,
      hexc_of, hclock_of, hLO0, hLI0, hLO, hLI, hΩolder_of, hΛk_of, hSt, hSn, hvlip_of, hxiT_of,
      hT3_of, hstretch_of, hψmono, hera, hfanAng_of, hsteer, hcontG, hcontXi, hmu_of, hthrE,
      hspeed0, hhalfExcR, hphase0, hγ, hlife, hcoreCn, hstJ⟩ :=
    hCH_of_chain_at_aux_feedA K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b T k pn.β
      pn.Λ hD hNR hlam CM hthr hhalf hlogN4 hR pn rfl rfl hpa c T' t₁ hrun₀
      hB' hreg₀ hlenS₀
  obtain ⟨hhess1_of, hhess_of, hhessC_of, hhessPar_of⟩ :=
    hCH_of_chain_at_aux_feedB K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b T k pn.β
      pn.Λ hD hNR hlam CM hthr hlogN4 hR pn rfl rfl hpa c T' t₁
      hrun₀ hB' hreg₀ hlenS₀
  obtain ⟨hthrConj, hthrκ, hthrκP, hthrNcr, hthrNcrAbs, hthrNnr, hthrNnrAbs, hslackCε, hslackCnk,
      hT12_of, hσw_of, hbase0_of, habsNew, hmuDiff_of⟩ :=
    hCH_of_chain_at_aux_feedC K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b T k pn.β
      pn.Λ hD hNR hlam CM hthr hlogN4 hR pn rfl rfl hpa c T' t₁
      hrun₀ hB' hreg₀ hlenS₀
  obtain ⟨hthrM, hthrM', hlinH2R, hoffH2, hoffAng⟩ :=
    hCH_of_chain_at_aux_feedTs K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b T k pn.β
      pn.Λ hD hNR hlam CM hthr hlogN4 hR pn rfl rfl hpa c T' t₁
      hrun₀ hB' hreg₀ hlenS₀ t₁ ⟨hrun₀.2.2.2.1, le_rfl⟩ hamanI
  subst ht₁
  have H := theoremHR_bootstrap (hchain :=
      { hD, hNR, hrun := hrun₀, hB', hreg := hreg₀, hlam := hlamR, hpa, hcwtOld, hlen := hlen2,
         hgrowOf := (hGF T' _ hrun₀ hB' hreg₀ hlenS₀).2.2.2.1,
        hgrowOfCn := (hGF T' _ hrun₀ hB' hreg₀ hlenS₀).2.2.2.2.1, hmuS_of :=
          (hGF T' _ hrun₀ hB' hreg₀ hlenS₀).2.2.2.2.2,
        hH1strict_of := (hGF T' _ hrun₀ hB' hreg₀ hlenS₀).1, hGexp_of :=
          (hGF T' _ hrun₀ hB' hreg₀ hlenS₀).2.1,
        hcapG_of := (hGF T' _ hrun₀ hB' hreg₀ hlenS₀).2.2.1, hhalf := hhalfR, hhalfExc :=
          hhalfExcR, henf, hthrEn, hthrCd, hlogN4 := hlogN4', hCrCn,
        hCr, hthrCn, hR := hR pn.aPrev c T' _ hrun₀ hB' hreg₀ hlamR hlenS₀, hρ, hf1, hL0core,
            hL0room, hexc_of, hclock_of, hLO0, hLI0, hLO, hLI,
        hΩolder_of, hΛk_of, hSt, hSn, hvlip_of, hxiT_of, hT12_of, hT3_of, hstretch_of, hψmono, hγ,
            hlife, hthrvlR, hvlCR, hcoreCn, hstJ, hera,
        hfanAng_of, hsteer, hcontG, hcontXi, hhess1_of, hmu_of, hthrE, hthrM', hthrConj, hthrκ,
            hthrκP, hμthrP, hthrNcr, hthrNcrAbs, hthrNnr,
        hthrNnrAbs, hslackCε, hslackCn := hslackCnk, hσw_of, hspeed0, hphase0, hbase0_of, habsNew,
            hmuDiff_of, hhess_of, hhessC_of, hhessPar_of })
    (htime := ⟨hthrM, hlinH2R, hoffH2, hoffAng⟩) (c := c) (T' := T') (hrun := hsrun) (ρ := ρ)
            (LO := LO) (LI := LI) (μB := μB)
  exact fun s hs ↦ ⟨H.1 s hs, H.2.1 s hs, fun htk t ht ↦
      ((H.2.2.1 s hs).2.2.2.2.2.2.2.2.2.2.2.1 htk t ht).2⟩

omit hη in
/-- Two stage members of the same control inside the horizon agree up to the earlier end time,
including the steering angle and the centre. -/
theorem stageMembers_unique_of_Lr
    (hKfix : (sfRcDen g b)⁻¹ ∈ Kc.fixed ∧ (sfRcSig g b)⁻¹ ∈ Kc.fixed)
    (T₁ T₂ : TowerData g κc Pr)
    (h₁ : T.IsStageRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T₁ k c pn.β pn.Λ pn.aPrev)
    (hB₁ : T₁.BaseOKRing Cn b) (hreg₁ : T₁.RunRegular k (T₁.pl.t (k + 1)))
    (hp₁ : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T₁ k c pn.β pn.Λ
      pn.aPrev (T₁.pl.t (k + 1)))
    (hlen₁ : T₁.pl.t (k + 1) ≤ T.pl.t k + (1.09 / T.pl.sigmaFlat (k - 1) +
        3.75 / (T.pl.steerSched (k + 1) *
          (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ))))
    (h₂ : T.IsStageRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T₂ k c pn.β pn.Λ pn.aPrev)
    (hB₂ : T₂.BaseOKRing Cn b) (hreg₂ : T₂.RunRegular k (T₂.pl.t (k + 1)))
    (hp₂ : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T₂ k c pn.β pn.Λ
      pn.aPrev (T₂.pl.t (k + 1)))
    (hlen₂ : T₂.pl.t (k + 1) ≤ T.pl.t k + (1.09 / T.pl.sigmaFlat (k - 1) +
        3.75 / (T.pl.steerSched (k + 1) *
          (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ)))) :
    Evolution.RunsAgreeUpTo T₁ T₂ k (min (T₁.pl.t (k + 1)) (T₂.pl.t (k + 1))) ∧
      ∀ t' ∈ Icc (T.pl.t k) (min (T₁.pl.t (k + 1)) (T₂.pl.t (k + 1))), T₂.pl.ψ t' = T₁.pl.ψ t' ∧
      T₂.xc t' = T₁.xc t' := by
  obtain ⟨hCM, henf, -, hnondeg, habs14⟩ := id hthr
  subst hpnβ hpnΛ
  obtain ⟨ΓOf, hU, hA, hBf, -⟩ := stepFactsR_suppliers (hD := hD) (hNR := hNR) (hηb := hηb)
      (CM := CM) (hCM := hCM) (hnondeg := hnondeg)
    (habs14 := habs14) (hhalf := hhalf) (henf := henf) (hthrEn := hthrEn) (hlogN4 := hlogN4)
      (hKfix := hKfix)
    (pn := pn) (hpnβ := rfl) (hpnΛ := rfl) (hpns := hpns) (hpa := hpa) (hlam := hlamP)
    (Dlo := c.D) (Dhi := c.D) (hDlo := c.lo) (hDhi := c.le)
  have hBOOT := hBOOT_of_bootstrap K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b T k
      pn.β pn.Λ hD hNR hlam CM hthr hhalf hthrEn hthrCd hlogN4 hR pn rfl rfl hpa c hGF
  have hc₁ := hBOOT T₁ h₁ hB₁ hreg₁ hp₁ hlen₁
  have hc₂ := hBOOT T₂ h₂ hB₂ hreg₂ hp₂ hlen₂
  have hψ₁ : ∀ v ∈ Icc 0 (T₁.pl.t (k + 1)), |deriv T₁.pl.ψ v| ≤ 1 :=
    psiDot_le_one_of_carried (hD := hD) (c := c) (T' := T₁) (t₁ := T₁.pl.t (k + 1)) (hrun := hp₁)
      (w := T₁.pl.t (k + 1))
      (hw := ⟨hp₁.2.2.2.1, le_rfl⟩) (hrate := fun s hs ↦ ((hc₁ s ⟨hs.1, hs.2.le⟩).2.1).1.2.1)
  have hψ₂ : ∀ v ∈ Icc 0 (T₂.pl.t (k + 1)), |deriv T₂.pl.ψ v| ≤ 1 :=
    psiDot_le_one_of_carried (hD := hD) (c := c) (T' := T₂) (t₁ := T₂.pl.t (k + 1)) (hrun := hp₂)
      (w := T₂.pl.t (k + 1))
      (hw := ⟨hp₂.2.2.2.1, le_rfl⟩) (hrate := fun s hs ↦ ((hc₂ s ⟨hs.1, hs.2.le⟩).2.1).1.2.1)
  have hag := stageRunR_unique Cn Cr Cε En K hK χ₀ hχ η T T₁ T₂ b hηb k hD.state.1 pn c c.D
      c.D le_rfl le_rfl
    (T₁.pl.t (k + 1)) (T₂.pl.t (k + 1)) ΓOf (fun Te ↦ (hU.2 Te).2.1) hA hBf
    hp₁ hB₁ hreg₁ hψ₁ hc₁ (Evolution.notLandedBefore_of_isStageRun K
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) T T₁ k c pn h₁)
    hp₂ hB₂ hreg₂ hψ₂ hc₂ (Evolution.notLandedBefore_of_isStageRun K
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) T T₂ k c pn h₂)
  exact ⟨hag, fun t' ht' ↦ ⟨(hag.1.1 t' ht'.2).symm, ((hag.2.2 t' ht'.2).1).symm⟩⟩

end StageLrChain
end Tower
end EulerBlowup.Ring
