/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed

public import EulerBlowup.StageStep.NextStage.Statement.SelectedMember
public import EulerBlowup.TowerData.Specification

/-!
# The ring step from Theorem H

`hStep_of_theoremH_ring` turns Theorem H on the ring into the tower step: under the thresholds, the
row hypotheses and the closing hypotheses of the stage, `HStepRing` holds, with the angle and `γ*`
bounds passed to the new tower and its new layer. The standing hypotheses `ChainAtHyps`,
`RingThresholdHyps` and the selection `theoremHR_select` are in
`EulerBlowup.StageStep.NextStage.Statement.Hypotheses`, and `theoremH_ring` is in
`EulerBlowup.StageStep.NextStage.Statement.SelectedMember`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower
open BoussinesqBlowup.Layer
section Main
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles}

/-- The angle and `γ*` bounds `0 < ψ₀ ≤ 1/100`, `γ* ≤ (log N)^(8/β + 4)` pass to the new tower and
its new layer. -/
private theorem hStep_of_theoremH_ring_aux_psiGamma (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀)
    (η : ℝ → ℝ) (NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ) (Kc : ThrConsts) (b : RingBaseParams g)
    (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (R : TowerData g κc Pr) (t₁ : ℝ)
    (hprun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K R k c
      βnext Λnext aPrevNext t₁)
    (hlam : NStar βnext ≤ (R.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
      Real.log ((R.pl.P (k + 1)).N) ∧
      R.pl.sigmaFlat k ≤ (R.pl.P (k + 1)).N ^ ((R.pl.P (k + 1)).β / 4) ∧
      Real.exp 1 ≤ (R.pl.P (k + 1)).N ∧
      T.pl.N k ≤ (Real.log ((R.pl.P (k + 1)).N) / (2 * (R.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β) ∧
      5.07 * (R.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((R.pl.P (k + 1)).N))
    (haman : aPrevNext = R.pl.frakAman k)
    (hAk : Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k ≤ R.pl.Agrad k (R.pl.manStart (k + 1)) ∧
      R.pl.Agrad k (R.pl.manStart (k + 1)) ≤ Real.exp 0.123 * T.pl.Aflat k)
    (hCr : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 8 / β + 4 ≤ Cr β)
    (hpsig : ∀ m, 1 ≤ m → m ≤ k → 0 < T.pl.psi0 m ∧ T.pl.psi0 m ≤ 1 / 100 ∧
      (T.pl.P m).gammaStar ≤ Real.log (T.pl.N m) ^ (8 / (T.pl.P m).β + 4)) :
    ∀ m, 1 ≤ m → m ≤ k + 1 → 0 < R.pl.psi0 m ∧ R.pl.psi0 m ≤ 1 / 100 ∧
      (R.pl.P m).gammaStar ≤ Real.log (R.pl.N m) ^ (8 / (R.pl.P m).β + 4) := by
  have hSR := hD.state.1
  have hκ : 0 < κc := hD.kpos
  obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl R.pl k hprun.1.pl hSR.t_mono
  have hψpin : R.pl.psi0 (k + 1) = T.pl.steerSched (k + 1) * aPrevNext ^ (-(1 / 3 : ℝ)) := by
    change (R.pl.P (k + 1)).psi0 = _
    unfold LayerParams.psi0
    rw [hprun.2.2.1, hprun.2.2.2.2.2.2.2.1]
  have hpa : κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ aPrevNext ∧
      aPrevNext ≤ κc * (Real.exp 0.123 * T.pl.Aflat k) := by
    rw [haman]; unfold Tower.TowerData.frakAman
    exact ⟨mul_le_mul_of_nonneg_left hAk.1 hκ.le, mul_le_mul_of_nonneg_left hAk.2 hκ.le⟩
  intro m hm1 hmk
  rcases Nat.lt_or_ge m (k + 1) with hlt | hge
  · have hmk' : m ≤ k := by omega
    have hP : R.pl.P m = T.pl.P m := (hsc m hmk').2.2.1
    have hN : R.pl.N m = T.pl.N m := (hsc m hmk').2.2.2.1
    have hψ : R.pl.psi0 m = T.pl.psi0 m := by grind
    rw [hψ, hP, hN]; exact hpsig m hm1 hmk'
  · have hm : m = k + 1 := by omega
    subst hm
    obtain ⟨h0, h1, -⟩ := psi0_next_facts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k
        βnext aPrevNext hD R
      hlam hpa hCr hψpin
    exact ⟨h0, h1, gammaStar_next_le_logpow K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k
        βnext aPrevNext hD R
      hlam hpa hψpin⟩

/-- The ring step from Theorem H: under the thresholds, row hypotheses and the closing hypotheses of
the stage, `HStepRing` holds. -/
theorem hStep_of_theoremH_ring {g : RingGeom} {κc : ℝ} (Pr : Profiles) (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ)
    (Kc : ThrConsts) (b : RingBaseParams g)
    (CM : ℕ → ℝ)
    (hthr : RingThresholdHyps κc Pr K hK χ₀ hχ η NStar Cr Cn Cε En EnFloor b CM)
    (hglob : ∀ (T : TowerData g κc Pr) (k : ℕ) (βnext : ℝ), 1 ≤ k → T.BaseOKRing Cn b →
      T.Ineq911At Cn b →
      T.State (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cn k → T.UsesKOn K (k - 1) (T.pl.t k) →
      T.SelfRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K k →
      T.pl.base.firstFreeLength / Real.sqrt (κc * T.pl.base.A0) ≤ Real.log (T.pl.N 1) →
      (T.pl.base.N0 ≤ Real.log (T.pl.N 1) ∧ T.pl.base.A0 ≤ Real.log (T.pl.N 1) ∧
        Real.sqrt (κc * T.pl.base.A0) ≤ Real.log (T.pl.N 1) ∧ b.Gbar0 ≤ Real.log (T.pl.N 1) ∧
        g.r₀⁻¹ ≤ Real.log (T.pl.N 1) ∧ g.r₀ ≤ Real.log (T.pl.N 1)) →
      (∀ m, 1 ≤ m → m ≤ k → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).childBuilt T Cr m) →
      (βnext = (T.pl.P k).β ∨ βnext = (T.pl.P k).β / 2) → (2 : ℝ) ^ (-((k : ℝ) - 1)) / 80 ≤ βnext →
      (∀ m, 1 ≤ m → m ≤ k → NStar (T.pl.P m).β ≤ T.pl.N m) →
      SolutionConstruction.Escalation.Esc NStar κc T.pl.frakA T.pl.rho k βnext →
      T.pl.Abs10Sched Cε (k + 1) →
      (∀ i, i ≤ k → ∀ s ∈ Icc (T.pl.t i) (T.pl.t k), SiteJetBoundsRing T (T.epsJRing Cε) i s) →
      (0 ≤ T.epsJRing Cε 0 ∧ T.epsJRing Cε 0 ≤ 1e-10 ∧
        T.epsJRing Cε 0 ≤ 2.7e-4 * (Real.exp (-0.05) * T.pl.psi0Sched 1) ^ 2) →
      (∀ m, 1 ≤ m → m ≤ k → ‖T.nodeRel m (T.pl.t m)‖ ≤
        T.pl.N m ^ (-2 + 2 * T.betaL m) * T.gaugeL Cd m ∧
        |inner ℝ (T.pl.xi m (T.pl.t m)) (T.nodeRel m (T.pl.t m))| ≤
            T.pl.N m ^ (-1 + T.betaL m) * T.gaugeL Cd m) →
      (∀ m, 1 ≤ m → m ≤ k → T.pl.H2m m (T.pl.t k)) →
      T.LjetsBase Cn 0 (T.pl.t k) →
      (∀ m, 1 ≤ m → m + 1 ≤ k → T.Lnode En m (T.pl.tIn m) (T.pl.t k)) →
            (1 ≤ k → T.LnodeGrow Cd k (T.pl.tIn k) (T.pl.t k)) →
      (∀ m, 1 ≤ m → m ≤ k → T.Ljets En m (T.pl.tIn m) (T.pl.t k)) →
      (∀ j, 1 ≤ j → j + 1 ≤ k → T.pl.N j ^ (-((T.pl.P j).β) / 2) ≤
            T.pl.psi0 (j + 1) * T.pl.gaugeJ Cn j) →
      (∀ u ∈ Icc 0 (T.pl.t k), ‖T.xcDot u‖ ≤
            16 * T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL (speedLetter En) 1 ^ 2) →
      (∀ u ∈ Icc 0 (T.pl.t k), |T.basePhaseOff u| ≤
            u * (T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL (phaseLetter En) 1)) →
      (∀ u ∈ Icc 0 (T.pl.t k), T.dTot 0 u ≤
            T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL (excLetter En) 1) →
      (∀ m, 1 ≤ m → m ≤ k → 0 < T.pl.psi0 m ∧ T.pl.psi0 m ≤ 1 / 100 ∧ (T.pl.P m).gammaStar ≤
            Real.log (T.pl.N m) ^ (8 / (T.pl.P m).β + 4)) →
      (∀ m, 1 ≤ m → m ≤ k → ∃ C : ℝ, 0 < C ∧ 2 * C ≤ (T.pl.P m).gauge (Cr (T.pl.P m).β) ∧
        T.pl.H1m m C (T.pl.t m) ∧ T.pl.H1m m (1.05 * C) (T.pl.t k)) →
      HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
            (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hhalf : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
      T'.gaugeL En j ≤ T'.gaugeL Cn j / 2)
    (hthrEn : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
            NEn (T'.pl.P j).β ≤ T'.pl.N j)
    (hthrCd : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
            NCd (T'.pl.P j).β ≤ T'.pl.N j)
    (hlogN4 : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
            4 ≤ Real.log (T'.pl.N j))
    (hfam : ∀ (T : TowerData g κc Pr) (k : ℕ) (βnext : ℝ),
      HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
            (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext →
      ∃ Λstar : ℝ,
        (∀ (aPrev' : ℝ) (c : Tower.ControlMember Tower.flatScheme)
            (T' : TowerData g κc Pr) (t₁ : ℝ),
          T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λstar aPrev' t₁ →
          NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
            Real.log ((T'.pl.P (k + 1)).N) ∧
          T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
            Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
      T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β) ∧
      5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N)) ∧
        ∃ aStar : ℝ, ∃ run : Tower.ControlMember Tower.flatScheme → TowerData g κc Pr,
          (∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) →
            Λstar = Real.log ((run c).pl.growth (k + 1) ((run c).pl.ofSlow k (8 / 5)))) ∧
          (∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) →
            T.IsStageRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K (run c) k c βnext Λstar aStar) ∧
            (∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) → (run c).BaseOKRing Cn b) ∧
          (∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) → ∀ T'' : TowerData g κc Pr,
            T.IsStageRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T'' k c βnext Λstar aStar →
            T''.BaseOKRing Cn b →
            T''.RunRegular k (T''.pl.t (k + 1)) →
            T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T'' k c βnext Λstar aStar
              (T''.pl.t (k + 1)) →
            T''.pl.t (k + 1) ≤ T.pl.t k + (1.09 / T.pl.sigmaFlat (k - 1) +
              3.75 / (T.pl.steerSched (k + 1) *
                (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ))) →
            ∀ t' ∈ Icc (T.pl.t k) (min ((run c).pl.t (k + 1)) (T''.pl.t (k + 1))),
              T''.pl.ψ t' = (run c).pl.ψ t' ∧ T''.xc t' = (run c).xc t') ∧
          (∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) →
            T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K (run c) k c βnext Λstar aStar
            ((run c).pl.t (k + 1)) ∧
            (run c).RunRegular k ((run c).pl.t (k + 1)) ∧
            ContDiffOn ℝ ∞ (run c).pl.ψ (Icc (T.pl.t k) ((run c).pl.t (k + 1))) ∧
            ContDiffOn ℝ ∞ (run c).xc (Icc 0 ((run c).pl.t (k + 1))) ∧
            (run c).node (k + 2) ((run c).pl.t (k + 1)) = (run c).xc ((run c).pl.t (k + 1)) ∧
            (∃ C : ℝ, 0 < C ∧ 2 * C ≤ ((run c).pl.P (k + 1)).gauge (Cr ((run c).pl.P (k + 1)).β) ∧
              ∀ s ∈ Icc (T.pl.t k) ((run c).pl.t (k + 1)), (run c).pl.H1m (k + 1) C s) ∧
            (∀ u ∈ Icc (T.pl.t k) ((run c).pl.t (k + 1)),
              (run c).pl.growth (k + 1) u * ((run c).pl.P (k + 1)).thetaSeed ≤
                32 * ((run c).pl.P (k + 1)).thetaPark) ∧
            (∀ u ∈ Icc (T.pl.t k) ((run c).pl.t (k + 1)), 0 < (run c).pl.growth (k + 1) u) ∧
            (∃ CX : ℝ, 0 < CX ∧ CX ≤ ((run c).pl.P (k + 1)).gauge (Cr ((run c).pl.P (k + 1)).β) ∧
              ∀ s ∈ Icc (T.pl.t k) ((run c).pl.t (k + 1)),
              ∀ R : Layer.NodeRecipeKin κc ((run c).pl.P (k + 1)).M ((run c).nbg (k + 1) s),
                (run c).IsKinOnRing (k + 1) s R →
                ∀ t ∈ Icc (T.pl.t k) s, Layer.PhaseRegimeRing g (R.X t) ((run c).pl.P (k + 1)).M
                  ((run c).pl.P (k + 1)).gammaStar CX
                  (((run c).pl.P (k + 1)).gammaStar * ((run c).pl.P (k + 1)).ell)) ∧
            (run c).pl.manStart (k + 1) ≤ (run c).pl.ofSlow k (8 / 5) ∧
            (run c).pl.ofSlow k (8 / 5) ≤ (run c).pl.t (k + 1) ∧
            (∀ sv : ℝ, 0 < sv →
              (∀ s ∈ Ico 0 sv, overTilt ((run c).pl.psi0 (k + 1)) (flatControl s)
                ((run c).pl.childC k ((run c).pl.ofSlow k s)) < 1) →
              overTilt ((run c).pl.psi0 (k + 1)) (flatControl sv)
                ((run c).pl.childC k ((run c).pl.ofSlow k sv)) = 1 →
              (run c).pl.ofSlow k sv ≤ (run c).pl.t (k + 1) → 1 ≤ sv) ∧
            (∀ u ∈ Icc (T.pl.t k) ((run c).pl.manStart (k + 1)),
              ∀ x ∈ segment ℝ (0 : R2) ((run c).nodeRel (k + 1) u),
              DifferentiableAt ℝ ((run c).GamFlat (k + 1) u) x ∧
              DifferentiableAt ℝ (fderiv ℝ ((run c).GamFlat (k + 1) u)) x ∧
                ‖fderiv ℝ (fderiv ℝ ((run c).GamFlat (k + 1) u)) x‖ ≤ (run c).gaugeL Cn (k + 1)) ∧
            (∀ τ' ∈ Icc ((run c).pl.manStart (k + 1)) ((run c).pl.t (k + 1)),
              ∀ t ∈ Icc (T.pl.t k) ((run c).pl.manStart (k + 1)),
              |((run c).nbg (k + 1) τ').kappaC t * Real.exp (-((run c).nbg (k + 1) τ').imu t) /
                  κc - 1| ≤ 1e-6) ∧
            (∀ s ∈ Icc (T.pl.t k) ((run c).pl.t (k + 1)),
              StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T (run c) k s ∧
                  StageCarried Cn T (run c) k s ∧
                (run c).LnodeGrow Cd (k + 1) ((run c).pl.tIn (k + 1)) s ∧
                  TowerEstimates.TowerData.ClassFacts (run c).pl k s ∧
                (∃ (Cring : ℕ → ℝ) (εring : ℝ),
                  RInputsRing (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T (run c) b Kc k c βnext
                  Λstar aStar s Cn Cε Cring εring ∧
                  ∀ m, 1 ≤ m → m ≤ k → 0 < Cring m ∧
                  2 * Cring m ≤ ((run c).pl.P m).gauge (Cn ((run c).pl.P m).β)) ∧
                StageExitRing T k (run c) s ∧
                (∀ m, 1 ≤ m → m ≤ k →
                  (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes (run c) Cn m s) ∧
                ((run c).pl.manStart (k + 1) ≤ s →
                  DressedManoeuvreRing (run c) k s ((run c).pl.t (k + 1))) ∧
                ((run c).pl.manStart (k + 1) ≤ s →
                  ∀ s' ∈ Icc 0 ((run c).pl.slow k s), |(run c).pl.realEps1 k s'| ≤ 0.0015 ∧
                  |(run c).pl.realEps2 k s'| ≤ 0.0015 ∧ |(run c).pl.realEps3 k s'| ≤ 0.0015 ∧
                  |(run c).pl.realLam k s'| ≤ 3.2e-4 ∧ |(run c).pl.realEta k s'| ≤ 1e-10) ∧
                (T.pl.t k < s →
                      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn (run c) Cn k s) ∧
                  StageWindowRing T k (run c) s ∧
                  (T.pl.t k < s → ∀ t ∈ Icc (T.pl.t k) s,
                    |((run c).nbg (k + 1) s).kappaC t / (κc * (run c).conjFactor (k + 1) t) - 1| ≤
                    1e-6 ∧ |((run c).nbg (k + 1) s).kappaC t| ≤ 2 * κc))) ∧
          (∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) →
                  Tower.TowerData.landingFn Tower.flatScheme k (fun c' ↦ (run c').pl) c.D = 0 →
            ∃ ε > 0, T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K (run c) k c βnext
                  Λstar aStar ((run c).pl.t (k + 1) + ε) ∧
            ContDiffOn ℝ ∞ (run c).pl.ψ (Icc (T.pl.t k) ((run c).pl.t (k + 1) + ε)) ∧
            ContDiffOn ℝ ∞ (run c).xc (Icc 0 ((run c).pl.t (k + 1) + ε)) ∧
            (run c).RunRegular k ((run c).pl.t (k + 1) + ε) ∧
            (c.D ≤ (if k = 1 then rbD2 else rsD2) →
              (∀ t' ∈ Ioo ((run c).pl.manStart (k + 1)) ((run c).pl.t (k + 1)), 0 <
                  (run c).pl.whatD (k + 1) t') ∧
                MonotoneOn ((run c).pl.growth (k + 1))
                  (Icc ((run c).pl.manStart (k + 1)) ((run c).pl.t (k + 1)))) ∧
            (∀ s ∈ Icc (T.pl.t k) ((run c).pl.t (k + 1) + ε),
              StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T (run c) k s ∧
                  StageCarried Cn T (run c) k s ∧
                (run c).LnodeGrow Cd (k + 1) ((run c).pl.tIn (k + 1)) s ∧
                  TowerEstimates.TowerData.ClassFacts (run c).pl k s ∧
                (∃ (Cring : ℕ → ℝ) (εring : ℝ),
                  RInputsRing (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T (run c) b Kc k c βnext
                  Λstar aStar s Cn Cε Cring εring ∧
                  ∀ m, 1 ≤ m → m ≤ k → 0 < Cring m ∧
                  2 * Cring m ≤ ((run c).pl.P m).gauge (Cn ((run c).pl.P m).β)) ∧
                StageExitRing T k (run c) s ∧
                (∀ m, 1 ≤ m → m ≤ k →
                  (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes (run c) Cn m s) ∧
                ((run c).pl.manStart (k + 1) ≤ s →
                  DressedManoeuvreRing (run c) k s ((run c).pl.t (k + 1) + ε)) ∧
                ((run c).pl.manStart (k + 1) ≤ s →
                  ∀ s' ∈ Icc 0 ((run c).pl.slow k s), |(run c).pl.realEps1 k s'| ≤ 0.0015 ∧
                  |(run c).pl.realEps2 k s'| ≤ 0.0015 ∧ |(run c).pl.realEps3 k s'| ≤ 0.0015 ∧
                  |(run c).pl.realLam k s'| ≤ 3.2e-4 ∧ |(run c).pl.realEta k s'| ≤ 1e-10) ∧
                (T.pl.t k < s →
                      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn (run c) Cn k s) ∧
                  StageWindowRing T k (run c) s ∧
                  (T.pl.t k < s → ∀ t ∈ Icc (T.pl.t k) s,
                    |((run c).nbg (k + 1) s).kappaC t / (κc * (run c).conjFactor (k + 1) t) - 1| ≤
                    1e-6 ∧ |((run c).nbg (k + 1) s).kappaC t| ≤ 2 * κc)) ∧
            (c.D ≤ (if k = 1 then rbD2 else rsD2) → ∃ tv : ℝ, T.pl.t k < tv ∧
                  tv < (run c).pl.t (k + 1) ∧
              ∀ R : Layer.NodeRecipeKin κc ((run c).pl.P (k + 1)).M ((run c).nbg (k + 1)
                  ((run c).pl.t (k + 1))),
                (run c).IsKinOnRing (k + 1) ((run c).pl.t (k + 1)) R →
                Layer.HabRing R ((run c).pl.psi0 (k + 1)) ((1e4 / (run c).pl.psi0 (k + 1)) ^ 2) tv
                  ((run c).pl.t (k + 1)) ((run c).pl.t (k + 1)) ∧
                Layer.HabSelDip R tv ((run c).pl.t (k + 1)) 0) ∧
        (c.D ≤ (if k = 1 then rbD2 else rsD2) →
          (run c).pl.growth (k + 1) ((run c).pl.t (k + 1)) * ((run c).pl.P (k + 1)).thetaSeed ≤
                  31 * ((run c).pl.P (k + 1)).thetaPark)) ∧
          ContinuousOn (Tower.TowerData.landingFn Tower.flatScheme k (fun c ↦ (run c).pl))
                  (Icc Tower.flatScheme.u0 (if k = 1 then rbD2 else rsD2)))
    (hR : ∀ (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)
                  (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr)
      (t₁ : ℝ), HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
                  (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext →
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrevNext t₁ →
                  T'.BaseOKRing Cn b → T'.RunRegular k t₁ →
      (NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
                  Real.log ((T'.pl.P (k + 1)).N) ∧
        T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
                  Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
        T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^
                  (4 / (T.pl.P k).β) ∧
        5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N)) →
      t₁ ≤ T.pl.t k + (1.09 / T.pl.sigmaFlat (k - 1) +
        3.75 / (T.pl.steerSched (k + 1) *
                  (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ))) →
      ∀ s ∈ Icc (T.pl.t k) t₁, (T'.pl.manStart (k + 1) ≤ s → aPrevNext = T'.pl.frakAman k) →
      (∀ s' ∈ Icc (T.pl.t k) s, StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k
                  s' ∧ StageCarried Cn T T' k s') →
      TowerEstimates.TowerData.ClassFacts T'.pl k s → WindowsEvalRing Cn T'.pl k s) :
    HStepRing Pr κc (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En b := by
  intro T₀ k βnext hk hbase hineq hS hUK hself hfree hbasesmall hbuilt hβ hβfloor _ hrule hEsc hN
      habs hjets heps0
    hdatum h2Park hLB0 hstrictL hgrowk hstrictJ hpsi0fl hspeed hphase hexc hpsig hh1Cr
  have hD := hglob T₀ k βnext hk hbase hineq hS hUK hself hfree hbasesmall hbuilt hβ hβfloor hN hEsc
      habs hjets heps0
    hdatum h2Park hLB0 hstrictL hgrowk hstrictJ hpsi0fl hspeed hphase hexc hpsig hh1Cr
  have hβ0 : 0 < βnext := lt_of_lt_of_le (by positivity) hβfloor
  obtain ⟨Λstar, hlamStar, hfam'⟩ := hfam T₀ k βnext hD
  obtain ⟨aStar, run, hrun, hBrun, hprun, -, hwin, hold, hnode, hrec, hslot, hdressK, -, -,
      ⟨Dc, hDlo, hDhi⟩, hcD, hcD2, hlandz, -, hNc,
      hΛfix, hexpΛ, hamp31, haStar, hlamAdm, hpsiR, hdatumR, hH2R, hgpos, hgain, hlen, hbuilt',
        hPDE, hSizes, hS', hh1CrR, hsr, hself', hselfOv, hregR, hburn, hjets', hEsc', -, -, -, -⟩ :=
    theoremH_ring K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b T₀ k βnext hD CM hthr
      (fun T' j hj _ h ↦ hhalf T' j hj h) (fun T' j hj _ h ↦ hthrEn T' j hj h)
        (fun T' j hj _ h ↦ hthrCd T' j hj h)
      (fun j hj hjk ↦ hlogN4 T₀ j hj (hN j hj hjk)) Λstar hlamStar hfam'
      (fun Λn aP c T' t₁ hr hB' hrg hlm hlS s hs ham hrecs hcf ↦
        hR T₀ k βnext Λn aP c T' t₁ hD hr hB' hrg hlm hlS s hs ham hrecs hcf)
  set R := run ⟨Dc, hDlo, hDhi⟩
  have hsr0 := hrun ⟨Dc, hDlo, hDhi⟩ hcD2
  have hA : T₀.pl.AgreesUpTo R.pl k := hsr0.agrees.pl
  obtain ⟨hsc, hss, hvs, hb⟩ :=
    BoussinesqBlowup.TowerEstimates.TowerData.agrees_scalars T₀.pl R.pl k hA hS.1.t_mono
  have hbn : (R.pl.P (k + 1)).β = βnext := hsr.beta
  have htk : R.pl.t k = T₀.pl.t k := (hsc k le_rfl).1
  have hP1 : R.pl.P 1 = T₀.pl.P 1 := (hsc 1 hk).2.2.1
  have hN1 : R.pl.N 1 = T₀.pl.N 1 := (hsc 1 hk).2.2.2.1
  have hPk : R.pl.P k = T₀.pl.P k := (hsc k le_rfl).2.2.1
  have hfA : R.pl.frakA k = T₀.pl.frakA k := (hsc k le_rfl).2.2.2.2.2.1
  have hρ : R.pl.rho k = T₀.pl.rho k := (hsc k le_rfl).2.2.2.2.2.2.1
  have hσk : R.pl.sigmaFlat k = T₀.pl.sigmaFlat k := (hsc k le_rfl).2.2.2.2.2.2.2.1
  have hσk1 : R.pl.sigmaFlat (k - 1) = T₀.pl.sigmaFlat (k - 1) :=
    (hsc (k - 1) (by omega)).2.2.2.2.2.2.2.1
  have hdsel : R.pl.Dsel k = Dc := hsr.dsel
  have htlt : T₀.pl.t k ≤ R.pl.t (k + 1) := (hsr0.tD_gt.1.trans hsr0.tD_gt.2).le
  have hsteer : (R.pl.P (k + 1)).steer = R.pl.steerSched (k + 1) := by
    rw [hsr.sched.1, (hss (k + 1) le_rfl).1]
  have haPrev : (R.pl.P (k + 1)).aPrev = R.pl.frakAman k := by rw [hsr.sched.2, hsr.aman]
  have hΛ' : (R.pl.P (k + 1)).Λ = Λstar := hsr.lam
  have habsR : R.pl.Abs10Sched Cε (k + 1) :=
    Tower.tower_prefixes_aux_abs10 Cε T₀.pl R.pl k (fun i hi ↦ (hsc i hi).2.2.1)
      (fun i hi ↦ (hsc i hi).2.2.2.1)
      (fun i hi ↦ (hss i hi).2) habs
  have habs' : R.pl.Abs10Sched Cε (k + 2) := by
    refine abs10_extend_ring (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cn Cε R k hk hS' habsR ?_
        ⟨by rw [hΛ']; exact hexpΛ, hamp31⟩ ?_ ?_ hsteer hD.kpos
    · rw [hbn]; exact (hD.nabs βnext hβ0).trans hNc
    · rw [hρ]; exact hgain
    · rw [hbn]; exact hβfloor
  have hrecT := hrec ⟨Dc, hDlo, hDhi⟩ hcD2 (R.pl.t (k + 1)) ⟨htlt, le_rfl⟩
  have hSN : StageNodes En R k (R.pl.t (k + 1)) :=
    hrecT.2.2.2.2.2.1 (hsr0.tD_gt.1.trans hsr0.tD_gt.2)
  have htIn : ∀ m, 1 ≤ m → m ≤ k + 1 → R.pl.tIn m ≤ R.pl.t (k + 1) := by
    intro m hm1 hmk
    obtain ⟨tv, h1, h2, -⟩ := hS'.2.birth m hm1 hmk
    have h3 : R.pl.t m ≤ R.pl.t (k + 1) :=
      (hS'.1.t_mono.le_iff_le (by change m ≤ k + 1; exact hmk)
          (by change k + 1 ≤ k + 1; exact le_rfl)).2 hmk
    linarith only [h1, h2, h3]
  have hgEC : R.gaugeL En 1 ≤ R.gaugeL Cn 1 / 2 :=
    hhalf R 1 le_rfl (by rw [hP1, hN1]; exact hN 1 le_rfl hk)
  have hspeedR : ∀ u ∈ Icc 0 (R.pl.t (k + 1)),
      ‖R.xcDot u‖ ≤ 16 * R.pl.N 1 ^ (-2 + 2 * R.betaL 1) * R.gaugeL (speedLetter En) 1 ^ 2 := by
    intro u hu
    rcases le_or_gt u (T₀.pl.t k) with hle | hlt
    · have hβ1 : R.betaL 1 = T₀.betaL 1 := by unfold TowerData.betaL; rw [hP1]
      have hgS : R.gaugeL (speedLetter En) 1 = T₀.gaugeL (speedLetter En) 1 := by
        unfold TowerData.gaugeL; rw [hP1]
      have hxd : R.xcDot u = T₀.xcDot u := by
        rcases lt_or_eq_of_le hle with hlt' | rfl
        · unfold TowerData.xcDot nodeVel
          have hev : R.xc =ᶠ[nhds u] T₀.xc :=
            Filter.eventually_of_mem (Iio_mem_nhds hlt') fun v hv ↦ hsr0.agrees.site v (le_of_lt hv)
          exact (hev.filter_mono nhdsWithin_le_nhds).derivWithin_eq (hsr0.agrees.site u hle)
        · exact hsr0.agrees.site_deriv
      rw [hxd, hN1, hβ1, hgS]
      exact hspeed u ⟨hu.1, hle⟩
    · exact hSN.2.2.2.2.2.2.1 u ⟨by rw [htk]; exact hlt.le, hu.2⟩
  have hxdA : ∀ u, u ≤ T₀.pl.t k → R.xcDot u = T₀.xcDot u := by
    intro u hle
    rcases lt_or_eq_of_le hle with hlt' | rfl
    · unfold TowerData.xcDot nodeVel
      have hev : R.xc =ᶠ[nhds u] T₀.xc :=
        Filter.eventually_of_mem (Iio_mem_nhds hlt') fun v hv ↦ hsr0.agrees.site v (le_of_lt hv)
      exact (hev.filter_mono nhdsWithin_le_nhds).derivWithin_eq (hsr0.agrees.site u hle)
    · exact hsr0.agrees.site_deriv
  have hβ1A : R.betaL 1 = T₀.betaL 1 := by unfold TowerData.betaL; rw [hP1]
  have hSNu : ∀ u, T₀.pl.t k < u → u ≤ R.pl.t (k + 1) → StageNodes En R k u := fun u hlt hle ↦
    (hrec ⟨Dc, hDlo, hDhi⟩ hcD2 u ⟨hlt.le, hle⟩).2.2.2.2.2.1 hlt
  have hexcR : ∀ u ∈ Icc 0 (R.pl.t (k + 1)), R.dTot 0 u ≤
      R.pl.N 1 ^ (-2 + 2 * R.betaL 1) * R.gaugeL (excLetter En) 1 := by
    intro u hu
    rcases le_or_gt u (T₀.pl.t k) with hle | hlt
    · have hgX : R.gaugeL (excLetter En) 1 = T₀.gaugeL (excLetter En) 1 := by
        unfold TowerData.gaugeL; rw [hP1]
      have hI : R.dTot 0 u = T₀.dTot 0 u := by
        unfold Tower.TowerData.dTot
        refine intervalIntegral.integral_congr fun v hv ↦ ?_
        rw [uIcc_of_le hu.1] at hv
        show ‖R.xcDot v‖ = ‖T₀.xcDot v‖
        rw [hxdA v (hv.2.trans hle)]
      rw [hI, hN1, hβ1A, hgX]
      exact hexc u ⟨hu.1, hle⟩
    · exact (hSNu u hlt hu.2).2.2.2.2.2.1
  have hphaseR : ∀ u ∈ Icc 0 (R.pl.t (k + 1)),
      |R.basePhaseOff u| ≤ u * (R.pl.N 1 ^ (-2 + 2 * R.betaL 1) * R.gaugeL (phaseLetter En) 1) := by
    intro u hu
    rcases le_or_gt u (T₀.pl.t k) with hle | hlt
    · have hgP : R.gaugeL (phaseLetter En) 1 = T₀.gaugeL (phaseLetter En) 1 := by
        unfold TowerData.gaugeL; rw [hP1]
      have hI : R.basePhaseOff u = T₀.basePhaseOff u := by
        unfold Tower.TowerData.basePhaseOff
        refine intervalIntegral.integral_congr fun v hv ↦ ?_
        rw [uIcc_of_le hu.1] at hv
        have hψv : R.pl.ψ v = T₀.pl.ψ v := hsr0.agrees.pl.control v (hv.2.trans hle)
        change inner ℝ (R.pl.xiN 0 v) (R.xcDot v) = inner ℝ (T₀.pl.xiN 0 v) (T₀.xcDot v)
        rw [hxdA v (hv.2.trans hle)]
        simp [Tower.TowerData.xiN, hψv]
      rw [hI, hN1, hβ1A, hgP]
      exact hphase u ⟨hu.1, hle⟩
    · exact (hSNu u hlt hu.2).2.2.2.2.2.2.2 u ⟨by rw [htk]; exact hlt.le, le_rfl⟩
  have hrecCPJ : ∀ s ∈ Icc (T₀.pl.t k) (R.pl.t (k + 1)), Tower.StageCond T₀.pl R.pl k s ∧
      StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr R k s ∧ StageJets Cε R k s :=
    fun s hs ↦ ⟨(hrec ⟨Dc, hDlo, hDhi⟩ hcD2 s hs).1, (hrec ⟨Dc, hDlo, hDhi⟩ hcD2 s hs).2.2.1,
      (hrec ⟨Dc, hDlo, hDhi⟩ hcD2 s hs).2.2.2.2.1⟩
  obtain ⟨-, -, hAk', -⟩ := manR_sched_aux_windows (c := ⟨Dc, hDlo, hDhi⟩) (T' := R)
      (t₁ := R.pl.t (k + 1)) (ts := R.pl.t (k + 1))
    (hD := hD) (hrun := hprun _ hcD2) (hts := ⟨htlt, le_rfl⟩) (hrec := hrecCPJ)
    (u := R.pl.manStart (k + 1)) (hu := ⟨hsr0.tD_gt.1.le, hsr0.tD_gt.2.le⟩)
  have hAflk : R.pl.Aflat k = T₀.pl.Aflat k := (hsc k le_rfl).2.2.2.2.1
  have hAk : Real.exp (-(1e-6 : ℝ)) * T₀.pl.Aflat k ≤ R.pl.Agrad k (R.pl.manStart (k + 1)) ∧
      R.pl.Agrad k (R.pl.manStart (k + 1)) ≤ Real.exp 0.123 * T₀.pl.Aflat k := by
        rw [← hAflk]; exact hAk'
  have hpsigR := hStep_of_theoremH_ring_aux_psiGamma K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T₀
      k βnext Λstar aStar hD
    ⟨Dc, hDlo, hDhi⟩ R (R.pl.t (k + 1)) (hprun _ hcD2)
    ⟨hlamAdm.1, hlamAdm.2.1, hlamAdm.2.2.1, hlamAdm.2.2.2.1, hlamAdm.2.2.2.2.1, hlamAdm.2.2.2.2.2.1⟩
      haStar hAk hD.cg hpsig
  have hamp32 : R.pl.growth (k + 1) (R.pl.t (k + 1)) * (R.pl.P (k + 1)).thetaSeed ≤
      32 * (R.pl.P (k + 1)).thetaPark :=
    hamp31.trans (by
      have h0 : 0 ≤ (R.pl.P (k + 1)).thetaPark := by
        unfold LayerParams.thetaPark
        exact Real.rpow_nonneg (by unfold LayerParams.N; exact (Real.exp_pos _).le) _
      linarith)
  refine ⟨R, hsr0.agrees, hbn, ?_, hEsc'⟩
  refine ⟨hS', hsr.usesK, ⟨⟨by rw [hdsel]; exact hDlo, by rw [hdsel]; exact hDhi⟩, ?_⟩,
      ⟨?_, by rw [hdsel]; exact hcD⟩,
    ⟨⟨by rw [hΛ']; exact hexpΛ, hamp32⟩, haPrev, hsteer⟩, ⟨by rw [hρ]; exact hgain, hgpos⟩, ?_,
      by rw [hbn]; exact hNc, ?_, ?_, ?_, ?_, ?_, habs', hjets',
    ⟨hPDE, hSizes, hSN, hdatumR, hH2R, (hnode _ hcD2 (R.pl.t (k + 1)) ⟨htlt, le_rfl⟩).2.1,
      (fun m hm hmk s hs ↦ hburn m hm hmk s ⟨by rw [← htk]; exact hs.1, hs.2⟩),
      fun m hm1 hmk ↦ hSN.1 m hm1 (by omega), fun _ ↦
        (hnode _ hcD2 (R.pl.t (k + 1)) ⟨htlt, le_rfl⟩).2.2.1,
      fun m hm1 hmk ↦ hSN.2.2.1 m hm1 hmk (htIn m hm1 hmk), hpsiR, hspeedR,
      hphaseR, hexcR,
      hpsigR, hh1CrR⟩,
      hbuilt', hself', hselfOv, hregR, hBrun _ hcD2, ?_, ?_, hslot _ hcD2,
    hdressK _ hcD2⟩
  · have h := hsr
    have e2 : (R.pl.P (k + 1)).aPrev = aStar := hsr.sched.2
    rw [← hbn, ← hΛ', ← e2] at h
    have hext : ∀ (c₁ c₂ : Tower.ControlMember Tower.flatScheme), c₁.D = c₂.D → c₁ = c₂ := by
      rintro ⟨a, _, _⟩ ⟨b', _, _⟩ (hab : a = b'); subst hab; rfl
    rw [hext ⟨R.pl.Dsel k, _, _⟩ ⟨Dc, hDlo, hDhi⟩ hdsel]; exact h
  · have h := hlandz
    unfold Tower.TowerData.landingFn at h
    rw [dite_eq_left ⟨hDlo, hDhi⟩] at h
    exact h
  · rw [htk, hvs k le_rfl]; exact hlen
  · rw [hbn]; exact Tower.tower_prefixes_aux_esc NStar κc _ _ _ _ k βnext hfA hρ hEsc
  · intro h2
    rw [hbn, hPk]
    refine ⟨fun h ↦
        (hrule h2).1 (Tower.tower_prefixes_aux_esc NStar κc _ _ _ _ k _ hfA.symm hρ.symm h),
      fun h ↦ (hrule h2).2 (fun h' ↦
        h (Tower.tower_prefixes_aux_esc NStar κc _ _ _ _ k _ hfA hρ h'))⟩
  · rw [htk]; exact hwin _ hcD2
  · intro t' ht' m hm1 hm2
    rw [htk] at ht'
    rcases lt_or_eq_of_le ht'.2 with hlt | rfl
    · obtain ⟨hL, hAb, hp, hsz, hf⟩ := hold _ hcD2 t' ⟨ht'.1, hlt⟩ m hm1 hm2
      exact ⟨hL, hAb, hp, hf, hsz⟩
    · refine ⟨⟨hS'.2.L m hm1 (by omega), hS'.2.Lnode m hm1 (by omega),
          hS'.2.Ljets m hm1 (by omega)⟩,
        fun hmk ↦ hS'.2.abandoned m (by omega), (hPDE m hm1 hm2).1, (hPDE m hm1 hm2).2,
          hSizes m hm1 hm2⟩
  · intro t' ht'
    rw [htk] at ht'
    exact ⟨(hnode _ hcD2 t' ht').1, (hnode _ hcD2 t' ht').2.1, (hnode _ hcD2 t' ht').2.2.2⟩
  · unfold TowerData.Ineq911At TowerData.gaugeL at hineq ⊢
    rw [hb, hP1, hN1]
    exact hineq
  · intro t' ht'
    rw [htk] at ht'
    have hr := hrec _ hcD2 t' ht'
    exact ⟨Tower.stageCond_congr_left T₀.pl R.pl R.pl k (fun i hi ↦ (hsc i hi).1) hσk t' hr.1,
      Tower.stageDrive_congr_left T₀.pl R.pl R.pl k htk hσk1 t' hr.2.1⟩

end Main
end Tower
end EulerBlowup.Ring
