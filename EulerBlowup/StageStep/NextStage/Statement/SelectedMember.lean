/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed
import EulerBlowup.StageStep.NextStage.GrowingJacobianBound.TraceGauge
import EulerBlowup.StageStep.NextStage.RunDressed
import EulerBlowup.TowerData.Transport
import EulerBlowup.TowerEstimates.Conclusion.Propagators
import Mathlib.Analysis.Real.Pi.Bounds

public import EulerBlowup.StageStep.NextStage.Statement.Hypotheses
public import BoussinesqBlowup.StageStep.Landing.PreCrossing
public import EulerBlowup.StageStep.NextStage.RunDressed.Manoeuvre

/-!
# Theorem H on the ring

`theoremH_ring` is Theorem H on the ring: from a family of stage runs that keep their records to
the end of the stage it selects the least hump length at which the landing function vanishes and
returns the landed member with the state and the escalation condition of the next stage. The proof
assembles the selected member with its records, landing facts and gap, the open facts of a stage
run and the inputs of the dressed manoeuvre at landing. The schedule condition `Abs10Sched` then
extends to stage `k + 2` (`abs10_extend_ring`).

## The step: from one stage of the ring tower to the next

The seventh step proves the ring step: from the state of the tower at the end of a stage, the next
stage exists, with the state and the escalation condition of the stage after it.

### Main results of the step

* `EulerBlowup.Ring.Tower.theoremH_ring`: from the stage hypotheses and a family of stage runs that
  keep their records to the end of the stage, there is a control `c*` whose run lands with the state
  and escalation condition of the next stage, the gap `δ_k ∈ [0.175 ψ₀, 0.311 ψ₀]`,
  `ψ₀ |ξ_{k+1}| ∈ [3.2, 5.7]` and slow time at most `3.8`.
* `EulerBlowup.Ring.Tower.theoremHR_select`: a landing function positive below `1.47` and
  nonpositive at some `D₁ ∈ [1.47, D_top]` has a first zero `D* ∈ [1.47, D₁]`.
* `EulerBlowup.Ring.Tower.hStep_of_theoremH_ring`: under the thresholds, the row hypotheses and the
  closing hypotheses of the stage, `HStepRing` holds.
* `EulerBlowup.Ring.Tower.hfam_of_Lr`: every control member gives a stage run, the runs agree before
  the crossing, and their gains stay within the caps.
* `EulerBlowup.Ring.Tower.lemmaH0R_of_Lr`: the stage family of a seeded window, with the continuous
  landing function `EulerBlowup.Ring.Tower.landingR_continuous` and the growth of the selected run
  `EulerBlowup.Ring.Tower.habR_of_selected_run`.
* `EulerBlowup.Ring.Tower.reduced_dressed_prefixR`: on a prefix of the manoeuvre the child
  coordinate solves the dressed reduced equation, with a `C¹` dressing in the big box for `k = 1`
  and in the small box for `k ≥ 2`.

### How the step works

As in the plane, after the manoeuvre start the steering angle of a stage is a reference solution
plus a flat excursion whose length `D` is the control. The landing function of the control is
continuous, positive below `1.47` and nonpositive at a larger length, and `theoremH_ring` selects
its least zero. `EulerBlowup/StageStep/StageFamily/` builds the family of runs over the controls
from a seeded window, `EulerBlowup/StageStep/StepRecordsR/` carries the step facts along a run, and
`EulerBlowup/StageStep/GrowthTailRing/` with the scalar comparisons
`EulerBlowup.StageStep.GainPair`, `EulerBlowup.StageStep.GrowthTail`,
`EulerBlowup.StageStep.OverTiltTail` and `EulerBlowup.StageStep.PreCrossTail` bounds the growth of
the child before and after the crossing. `EulerBlowup/StageStep/TheoremH/` closes the stage: the
chain step with its open and closed halves and its PDE records, the free window and the dressed
manoeuvre, the burn-in, the drive and the bootstrap, the rows at the nodes and the centre, and the
next state.

### Earlier and later steps

StageStep takes the layers from `EulerBlowup/Layer/`, the tower data and the step from
`EulerBlowup/TowerData/`, the estimates of the older layers from `EulerBlowup/TowerEstimates/`, and
the local step, the stage laws and the rows from `EulerBlowup/Evolution/`. `EulerBlowup/Tower/` uses
the growth tails, the chain lemmas, the node rows and backgrounds and the inputs of the stage
estimates for the base stage, and `EulerBlowup/SolutionConstruction/` uses `hfam_of_Lr`, the
kinematic records and the next state.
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

/-- `H1` constants for all layers of the selected run: the landed layers keep theirs and the new
layer gets one from the growing bound. -/
private theorem theoremH_ring_aux_selected_aux_h1Cr (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀)
    (η : ℝ → ℝ) (NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ) (Kc : ThrConsts) (b : RingBaseParams g)
    (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (R : TowerData g κc Pr) (hA : T.pl.AgreesUpTo R.pl k)
    (hh1 : ∀ m, 1 ≤ m → m ≤ k → ∃ C : ℝ, 0 < C ∧ 2 * C ≤ (T.pl.P m).gauge (Cr (T.pl.P m).β) ∧
      T.pl.H1m m C (T.pl.t m) ∧ T.pl.H1m m (1.05 * C) (T.pl.t k))
    (Cring : ℕ → ℝ) (εring : ℝ)
    (HR : RInputsRing (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T R b Kc k c βnext Λnext aPrevNext
      (R.pl.t (k + 1)) Cn Cε Cring εring)
    (hG1 : ∃ C : ℝ, 0 < C ∧ 2 * C ≤ (R.pl.P (k + 1)).gauge (Cr (R.pl.P (k + 1)).β) ∧
      ∀ s ∈ Icc (T.pl.t k) (R.pl.t (k + 1)), R.pl.H1m (k + 1) C s)
    (hG5 : ∀ u ∈ Icc (T.pl.t k) (R.pl.t (k + 1)), 0 < R.pl.growth (k + 1) u) :
    ∀ m, 1 ≤ m → m ≤ k + 1 → ∃ C : ℝ, 0 < C ∧ 2 * C ≤ (R.pl.P m).gauge (Cr (R.pl.P m).β) ∧
      R.pl.H1m m C (R.pl.t m) ∧ R.pl.H1m m (1.05 * C) (R.pl.t (k + 1)) := by
  have hk : 1 ≤ k := hD.hk
  have hSR := hD.state.1
  obtain ⟨hsc, htIn2, -, -, -, hsite, -, -, hkin, -, -, -⟩ :=
    Tower.state_transport_aux_dict T.pl R.pl k hA hk hSR.t_zero hSR.t_mono
  have htmono : ∀ i j, i ≤ j → j ≤ k → T.pl.t i ≤ T.pl.t j := fun i j hij hjk ↦
    hSR.t_mono.monotoneOn (show i ≤ k by omega) (show j ≤ k from hjk) hij
  have hh1' : ∀ m, ∃ C : ℝ, (1 ≤ m → m ≤ k → 0 < C ∧ 2 * C ≤ (T.pl.P m).gauge (Cr (T.pl.P m).β) ∧
      T.pl.H1m m C (T.pl.t m) ∧ T.pl.H1m m (1.05 * C) (T.pl.t k)) := by
    intro m
    by_cases hm : 1 ≤ m ∧ m ≤ k
    · obtain ⟨C, h⟩ := hh1 m hm.1 hm.2
      exact ⟨C, fun _ _ ↦ h⟩
    · exact ⟨0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hm⟩
  choose C' hC' using hh1'
  have hH1R : ∀ m, 1 ≤ m → m ≤ k → R.pl.H1m m (C' m) (R.pl.t m) := by
    intro m hm hmk s hs u hu
    have htm : R.pl.t m = T.pl.t m := (hsc m hmk).1
    have htIn : R.pl.tIn m = T.pl.tIn m := (htIn2 m (by omega)).2
    have htmk : T.pl.t m ≤ T.pl.t k := htmono m k hmk le_rfl
    rw [htm] at hs hu
    have hs' : s ≤ T.pl.t k := hs.2.trans htmk
    have hu' : u ≤ T.pl.t k := hu.2.trans htmk
    have hg : ∀ t', t' ≤ T.pl.t k → R.pl.growth m t' = T.pl.growth m t' := fun t' ht' ↦
      (hsite m hmk t' ht').2.2.2.2.2.2.2.2.1
    rw [(hkin m hmk s hs' u hu').2, hg s hs', hg u hu']
    exact (hC' m hm hmk).2.2.1 s ⟨by rw [← htIn]; exact hs.1, hs.2⟩ u hu
  have HR' : RInputsRing (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T R b Kc k c βnext Λnext
      aPrevNext (R.pl.t (k + 1)) Cn Cε C' εring :=
    { HR with H1own := hH1R }
  have htkle : T.pl.t k ≤ R.pl.t (k + 1) := HR.run.2.2.2.1
  intro m hm1 hm
  rcases Nat.lt_or_ge m (k + 1) with hlt | hge
  · have hmk : m ≤ k := by omega
    obtain ⟨h0, h2, -, -⟩ := hC' m hm1 hmk
    have hPm : R.pl.P m = T.pl.P m := (hsc m hmk).2.2.1
    exact ⟨C' m, h0, by rw [hPm]; exact h2, hH1R m hm1 hmk,
        (RInputsRing.h1m_of_landed HR' m hm1 hmk).2⟩
  · have hm' : m = k + 1 := by omega
    subst hm'
    obtain ⟨C1, h0, h2, hH⟩ := hG1
    have htk : R.pl.t k = T.pl.t k := (hsc k le_rfl).1
    have htIn1 : R.pl.tIn (k + 1) = T.pl.t k := by cas
    refine ⟨C1, h0, h2, hH _ ⟨htkle, le_rfl⟩, fun s hs u hu ↦ ?_⟩
    have hgu : 0 ≤ R.pl.growth (k + 1) u :=
      (hG5 u ⟨by rw [← htIn1]; exact hs.1.trans hu.1, hu.2⟩).le
    calc ‖R.pl.Rhat (k + 1) u s‖ * R.pl.growth (k + 1) s ≤
          C1 * R.pl.growth (k + 1) u := hH _ ⟨htkle, le_rfl⟩ s hs u hu
      _ ≤ 1.05 * C1 * R.pl.growth (k + 1) u := by nlinarith

set_option maxHeartbeats 800000 in
-- 236507 heartbeats: 25 `omega`, 17 `linarith`, 6 `simp`; 392-line proof, 230-line statement
/-- The selected member of the ring stage family: a control `c*` whose run lands, with its state,
records, landing facts, gap `δ_k ∈ [0.175 ψ₀, 0.311 ψ₀]`, `ψ₀ |ξ_{k+1}| ∈ [3.2, 5.7]` and slow time
at most `3.8` at landing. -/
private theorem theoremH_ring_aux_selected (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ)
    (Kc : ThrConsts) (b : RingBaseParams g)
    (T : TowerData g κc Pr) (k : ℕ) (βnext : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (CM : ℕ → ℝ)
    (hthr : RingThresholdHyps κc Pr K hK χ₀ hχ η NStar Cr Cn Cε En EnFloor b CM)
    (hhalf : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → j ≤ k + 1 →
      NStar (T'.pl.P j).β ≤ T'.pl.N j →
      T'.gaugeL En j ≤ T'.gaugeL Cn j / 2)
    (hthrEn : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → j ≤ k + 1 → NStar (T'.pl.P j).β ≤
      T'.pl.N j → NEn (T'.pl.P j).β ≤ T'.pl.N j)
    (hthrCd : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → j ≤ k + 1 → NStar (T'.pl.P j).β ≤
      T'.pl.N j → NCd (T'.pl.P j).β ≤ T'.pl.N j)
    (hlogN4 : ∀ j, 1 ≤ j → j ≤ k → 4 ≤ Real.log (T.pl.N j))
    (Λstar : ℝ)
    (hlamStar : ∀ (aPrev' : ℝ) (c : Tower.ControlMember Tower.flatScheme)
      (T' : TowerData g κc Pr) (t₁ : ℝ),
        T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λstar aPrev' t₁ →
        NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
          Real.log ((T'.pl.P (k + 1)).N) ∧
        T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
        Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
      T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β) ∧
      5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N))
    (hR : ∀ (Λnext aPrevNext : ℝ) (c : Tower.ControlMember Tower.flatScheme)
      (T' : TowerData g κc Pr) (t₁ : ℝ),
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
      TowerEstimates.TowerData.ClassFacts T'.pl k s → WindowsEvalRing Cn T'.pl k s)
    (aStar : ℝ) (run : Tower.ControlMember Tower.flatScheme → TowerData g κc Pr)
    (hΛid : ∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) →
      Λstar = Real.log ((run c).pl.growth (k + 1) ((run c).pl.ofSlow k (8 / 5))))
    (hrun : ∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) →
      T.IsStageRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K (run c) k c βnext Λstar aStar)
    (hBrun : ∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) → (run c).BaseOKRing Cn b)
    (huniq : ∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) → ∀ T'' : TowerData g κc Pr,
      T.IsStageRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T'' k c βnext Λstar aStar →
      T''.BaseOKRing Cn b →
      T''.RunRegular k (T''.pl.t (k + 1)) →
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T'' k c βnext Λstar aStar
        (T''.pl.t (k + 1)) →
      T''.pl.t (k + 1) ≤ T.pl.t k + (1.09 / T.pl.sigmaFlat (k - 1) +
        3.75 / (T.pl.steerSched (k + 1) *
          (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ))) →
      ∀ t' ∈ Icc (T.pl.t k) (min ((run c).pl.t (k + 1)) (T''.pl.t (k + 1))),
      T''.pl.ψ t' = (run c).pl.ψ t' ∧ T''.xc t' = (run c).xc t')
    (h4a : ∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) →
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
      (run c).pl.manStart (k + 1) ≤ (run c).pl.ofSlow k (8 / 5) ∧ (run c).pl.ofSlow k (8 / 5) ≤
        (run c).pl.t (k + 1) ∧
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
          RInputsRing (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T (run c) b Kc k c βnext Λstar aStar
          s Cn Cε Cring εring ∧
      ∀ m, 1 ≤ m → m ≤ k → 0 < Cring m ∧
          2 * Cring m ≤ ((run c).pl.P m).gauge (Cn ((run c).pl.P m).β)) ∧
      StageExitRing T k (run c) s ∧
      (∀ m, 1 ≤ m → m ≤ k → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes (run c) Cn m s) ∧
      ((run c).pl.manStart (k + 1) ≤ s → DressedManoeuvreRing (run c) k s ((run c).pl.t (k + 1))) ∧
      ((run c).pl.manStart (k + 1) ≤ s →
      ∀ s' ∈ Icc 0 ((run c).pl.slow k s), |(run c).pl.realEps1 k s'| ≤ 0.0015 ∧
          |(run c).pl.realEps2 k s'| ≤ 0.0015 ∧ |(run c).pl.realEps3 k s'| ≤ 0.0015 ∧
          |(run c).pl.realLam k s'| ≤ 3.2e-4 ∧ |(run c).pl.realEta k s'| ≤ 1e-10) ∧
      (T.pl.t k < s → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn (run c) Cn k s) ∧
        StageWindowRing T k (run c) s ∧
        (T.pl.t k < s → ∀ t ∈ Icc (T.pl.t k) s,
          |((run c).nbg (k + 1) s).kappaC t / (κc * (run c).conjFactor (k + 1) t) - 1| ≤ 1e-6 ∧
          |((run c).nbg (k + 1) s).kappaC t| ≤ 2 * κc)))
    (h4c : ∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) →
          Tower.TowerData.landingFn Tower.flatScheme k (fun c' ↦ (run c').pl) c.D = 0 →
      ∃ ε > 0, T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K (run c) k c βnext Λstar
          aStar ((run c).pl.t (k + 1) + ε) ∧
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
          RInputsRing (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T (run c) b Kc k c βnext Λstar aStar
          s Cn Cε Cring εring ∧
      ∀ m, 1 ≤ m → m ≤ k → 0 < Cring m ∧
          2 * Cring m ≤ ((run c).pl.P m).gauge (Cn ((run c).pl.P m).β)) ∧
      StageExitRing T k (run c) s ∧
      (∀ m, 1 ≤ m → m ≤ k → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes (run c) Cn m s) ∧
      ((run c).pl.manStart (k + 1) ≤ s →
          DressedManoeuvreRing (run c) k s ((run c).pl.t (k + 1) + ε)) ∧
      ((run c).pl.manStart (k + 1) ≤ s →
      ∀ s' ∈ Icc 0 ((run c).pl.slow k s), |(run c).pl.realEps1 k s'| ≤ 0.0015 ∧
          |(run c).pl.realEps2 k s'| ≤ 0.0015 ∧ |(run c).pl.realEps3 k s'| ≤ 0.0015 ∧
          |(run c).pl.realLam k s'| ≤ 3.2e-4 ∧ |(run c).pl.realEta k s'| ≤ 1e-10) ∧
      (T.pl.t k < s → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn (run c) Cn k s) ∧
        StageWindowRing T k (run c) s ∧
        (T.pl.t k < s → ∀ t ∈ Icc (T.pl.t k) s,
          |((run c).nbg (k + 1) s).kappaC t / (κc * (run c).conjFactor (k + 1) t) - 1| ≤ 1e-6 ∧
          |((run c).nbg (k + 1) s).kappaC t| ≤ 2 * κc)) ∧
      (c.D ≤ (if k = 1 then rbD2 else rsD2) → ∃ tv : ℝ, T.pl.t k < tv ∧ tv < (run c).pl.t (k + 1) ∧
      ∀ R : Layer.NodeRecipeKin κc ((run c).pl.P (k + 1)).M ((run c).nbg (k + 1)
          ((run c).pl.t (k + 1))),
      (run c).IsKinOnRing (k + 1) ((run c).pl.t (k + 1)) R →
      Layer.HabRing R ((run c).pl.psi0 (k + 1)) ((1e4 / (run c).pl.psi0 (k + 1)) ^ 2) tv
          ((run c).pl.t (k + 1)) ((run c).pl.t (k + 1)) ∧
      Layer.HabSelDip R tv ((run c).pl.t (k + 1)) 0) ∧
      (c.D ≤ (if k = 1 then rbD2 else rsD2) →
        (run c).pl.growth (k + 1) ((run c).pl.t (k + 1)) * ((run c).pl.P (k + 1)).thetaSeed ≤
          31 * ((run c).pl.P (k + 1)).thetaPark))
    (hcont : ContinuousOn (Tower.TowerData.landingFn Tower.flatScheme k (fun c ↦ (run c).pl))
          (Icc Tower.flatScheme.u0 (if k = 1 then rbD2 else rsD2)))
    (hdress : RunDressedOn (if k = 1 then rbD2 else rsD2) k (fun c ↦ (run c).pl)) :
    ∃ cstar : Tower.ControlMember Tower.flatScheme, cstar.D ∈ Icc (1.47 : ℝ) 1.60 ∧
          cstar.D ≤ (if k = 1 then rbD2 else rsD2) ∧
        Tower.TowerData.landingFn Tower.flatScheme k (fun c ↦ (run c).pl) cstar.D = 0 ∧
        (∀ D, Tower.flatScheme.u0 ≤ D → D < cstar.D →
          0 < Tower.TowerData.landingFn Tower.flatScheme k (fun c ↦ (run c).pl) D) ∧
        NStar βnext ≤ (run cstar).pl.N (k + 1) ∧
        Λstar = Real.log ((run cstar).pl.growth (k + 1) ((run cstar).pl.ofSlow k (8 / 5))) ∧
        Real.exp Λstar ≤ (run cstar).pl.growth (k + 1) ((run cstar).pl.t (k + 1)) ∧
        (run cstar).pl.growth (k + 1) ((run cstar).pl.t (k + 1)) *
          ((run cstar).pl.P (k + 1)).thetaSeed ≤ 31 * ((run cstar).pl.P (k + 1)).thetaPark ∧
        aStar = (run cstar).pl.frakAman k ∧
        (NStar βnext ≤ ((run cstar).pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
          Real.log (((run cstar).pl.P (k + 1)).N) ∧
            (run cstar).pl.sigmaFlat k ≤
              ((run cstar).pl.P (k + 1)).N ^ (((run cstar).pl.P (k + 1)).β / 4) ∧
          Real.exp 1 ≤ ((run cstar).pl.P (k + 1)).N ∧
        T.pl.N k ≤ (Real.log (((run cstar).pl.P (k + 1)).N) / (2 * ((run cstar).pl.P (k + 1)).β)) ^
          (4 / (T.pl.P k).β) ∧
        5.07 * ((run cstar).pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤
          Real.log (((run cstar).pl.P (k + 1)).N) ∧ (run cstar).pl.t (k + 1) - T.pl.t k ≤ 2) ∧
        (∀ j, 1 ≤ j → j + 1 ≤ k + 1 → (run cstar).pl.N j ^ (-(((run cstar).pl.P j).β) / 2) ≤
          (run cstar).pl.psi0 (j + 1) * (run cstar).pl.gaugeJ Cn j) ∧
        (∀ m, 1 ≤ m → m ≤ k + 1 → ‖(run cstar).nodeRel m ((run cstar).pl.t m)‖ ≤
          (run cstar).pl.N m ^ (-2 + 2 * (run cstar).betaL m) * (run cstar).gaugeL Cd m ∧
          |inner ℝ ((run cstar).pl.xi m ((run cstar).pl.t m))
              ((run cstar).nodeRel m ((run cstar).pl.t m))| ≤
            (run cstar).pl.N m ^ (-1 + (run cstar).betaL m) * (run cstar).gaugeL Cd m) ∧
        (∀ m, 1 ≤ m → m ≤ k + 1 → (run cstar).pl.H2m m ((run cstar).pl.t (k + 1))) ∧
        0 < (run cstar).pl.growth (k + 1) ((run cstar).pl.t (k + 1)) ∧
        0.634 * T.pl.rho k ^ (1 / 2 : ℝ) ≤ ((run cstar).pl.P (k + 1)).Λ ∧
        (run cstar).pl.t (k + 1) - T.pl.t k ≤ T.pl.varsigma k ∧
        (∀ m, 1 ≤ m → m ≤ k + 1 →
              (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).childBuilt (run cstar) Cr m) ∧
        StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr (run cstar) k
              ((run cstar).pl.t (k + 1)) ∧
              StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr (run cstar) k
              ((run cstar).pl.t (k + 1)) ∧
        (run cstar).State (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cn (k + 1) ∧
        (∀ m, 1 ≤ m → m ≤ k + 1 → ∃ C : ℝ, 0 < C ∧
              2 * C ≤ ((run cstar).pl.P m).gauge (Cr ((run cstar).pl.P m).β) ∧
          (run cstar).pl.H1m m C ((run cstar).pl.t m) ∧
              (run cstar).pl.H1m m (1.05 * C) ((run cstar).pl.t (k + 1))) ∧
        (run cstar).IsStageRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K (run cstar) k cstar βnext
              Λstar aStar ∧ (run cstar).SelfRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K (k + 1) ∧
        (∃ (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ), (run cstar).pl.t k ≤ t₁ ∧
              t₁ < (run cstar).pl.t (k + 1) ∧
          (run cstar).IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K (run cstar) (k - 1) c
              ((run cstar).pl.P k).β ((run cstar).pl.P k).Λ ((run cstar).pl.P k).aPrev t₁ ∧
          (run cstar).RunRegular (k - 1) t₁) ∧
        (run cstar).RunRegular k ((run cstar).pl.t (k + 1)) ∧
        (∀ m, 1 ≤ m → m ≤ k + 1 → ∀ s ∈ Icc (T.pl.t k) ((run cstar).pl.t (k + 1)),
          ((run cstar).pl.N (m - 1))⁻¹ ≤ 2 / ((run cstar).nbg m s).sigma κc) ∧
        (∀ i, i ≤ k + 1 → ∀ s ∈ Icc ((run cstar).pl.t i) ((run cstar).pl.t (k + 1)),
          SiteJetBoundsRing (run cstar) ((run cstar).epsJRing Cε) i s) ∧
        SolutionConstruction.Escalation.Esc NStar κc (run cstar).pl.frakA (run cstar).pl.rho
              (k + 1) βnext ∧
        (run cstar).pl.clock k ((run cstar).pl.t (k + 1)) ∈ Icc (2.12 : ℝ) 2.42 ∧
        (run cstar).pl.delta k ((run cstar).pl.t (k + 1)) ∈
          Icc (0.175 * (run cstar).pl.psi0 (k + 1)) (0.311 * (run cstar).pl.psi0 (k + 1)) ∧
        (run cstar).pl.psi0 (k + 1) * ‖(run cstar).pl.xiN (k + 1) ((run cstar).pl.t (k + 1))‖ ∈
              Icc (3.2 : ℝ) 5.7 ∧
        (run cstar).pl.slow k ((run cstar).pl.t (k + 1)) ≤ 3.8 := by
  obtain ⟨-, _, _, -, -, hCrCn, -, -, -, -, -, -, -, -, -, -, -, hslackCn⟩ := id hthr
  have hk := hD.hk
  have hSR := hD.state.1
  have hκ := hD.kpos
  have hpr := fun c (hc : c.D ≤ (if k = 1 then rbD2 else rsD2)) ↦ (h4a c hc).1
  have hregA := fun c (hc : c.D ≤ (if k = 1 then rbD2 else rsD2)) ↦ (h4a c hc).2.1
  have htup := fun c (hc : c.D ≤ (if k = 1 then rbD2 else rsD2)) ↦
      (h4a c hc).2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hrecA : ∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) →
      ∀ s ∈ Icc (T.pl.t k) ((run c).pl.t (k + 1)),
      StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T (run c) k s :=
        fun c hc s hs ↦ (htup c hc s hs).1
  have hmsle : ∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) → (run c).pl.manStart (k + 1) ≤
      (run c).pl.t (k + 1) := fun c hc ↦ (hrun c hc).tD_gt.2.le
  have htkle : ∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) →
      T.pl.t k ≤ (run c).pl.t (k + 1) := fun c hc ↦
    ((hrun c hc).tD_gt.1.trans (hrun c hc).tD_gt.2).le
  have hlevel : ∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) →
      0 < inner ℝ (perp ((run c).pl.xiN (k + 1) ((run c).pl.manStart (k + 1))))
      ((run c).pl.xiN k ((run c).pl.manStart (k + 1))) := by
    intro c hc
    have hrc := hrecA c hc _ ⟨(hrun c hc).tD_gt.1.le, hmsle c hc⟩
    exact hrc.2.1.2.2.2.1
  obtain ⟨hposD, D₁, hD₁, D₂, _, hf₁, hf₂, hD1b, hD1s⟩ :=
    theoremHR_landing_sign hD.lw T k hk βnext Λstar aStar run hrun hdress hlevel
  have hDtop : (if k = 1 then rbD2 else rsD2) ≤ Tower.flatScheme.Dhi := by
    rw [Tower.flatScheme.Dhi_eq]; split_ifs <;> norm_num [rbD2, rsD2]
  have hD₁top : D₁ ≤ (if k = 1 then rbD2 else rsD2) := by
    split_ifs with h1
    · exact hD1b
    · exact hD1s (by omega)
  obtain ⟨cstar, hcI', _, hzero, hfirst⟩ :=
    theoremHR_select (Tower.TowerData.landingFn Tower.flatScheme k (fun c ↦ (run c).pl))
      (if k = 1 then rbD2 else rsD2) hDtop
      hcont D₁ ⟨hD₁.1, hD₁top⟩ hf₁ hposD
  have hcDle : cstar.D ≤ (if k = 1 then rbD2 else rsD2) := hcI'.2
  have hcI : cstar.D ∈ Icc (1.47 : ℝ) 1.60 :=
    ⟨hcI'.1, by have := hcI'.2.trans hDtop; rwa [Tower.flatScheme.Dhi_eq] at this⟩
  refine ⟨cstar, hcI, hcDle, hzero, hfirst, ?_⟩
  obtain ⟨hprR, hregR, hψC, hxcC, hnodeNext, hH1, hamp, hGpos, hCX, hms85, h85t,
      hsv, hhessW, hκW, htupR⟩ := h4a cstar hcDle
  obtain ⟨ε, hε, hover, hψCε, hxcε, hregε, hwm, htupε, hhab, hamp31g⟩ := h4c cstar hcDle hzero
  have hamp31 := hamp31g hcDle
  obtain ⟨hwpos, hmono⟩ := hwm hcDle
  have hsr := hrun cstar hcDle
  obtain ⟨hrecT, hcarT, hgrowCdT, hclassT, ⟨Cring, εring, HR, hCring⟩, hexitT, hsizesCn, hdmT,
      hboxT, hgrowCnT, hwinRowsT, hκCT⟩ :=
    htupR _ ⟨htkle cstar hcDle, le_rfl⟩
  have hdm := hdmT (hmsle cstar hcDle)
  obtain ⟨hψpos, hψ800, hexitMS, hΩwin⟩ := hexitT
  have hψ₀le : (run cstar).pl.psi0 (k + 1) ≤ 0.01 := hψ800.trans (by norm_num)
  have htl := tauTilt_hold_eq_arctan (c := cstar) (T' := run cstar)
      (t₁ := (run cstar).pl.t (k + 1) + ε)
    (hSR := hSR) (hrun := hsr) (hpart := hover) (hreg := hregε) (ht₁ := by linarith)
    (hψ₀le := hψ₀le)
  have htauland := htl ((run cstar).pl.t (k + 1)) ⟨le_rfl, by linarith⟩
  have hman : |(run cstar).pl.Agrad k ((run cstar).pl.t (k + 1)) / (run cstar).pl.Agrad k
      ((run cstar).pl.manStart (k + 1)) - 1| ≤ 0.0014 ∧
      (run cstar).pl.khat k ((run cstar).pl.t (k + 1)) ∈ Icc (0.991 : ℝ) 1.002 ∧
      (run cstar).pl.Omega k ((run cstar).pl.manStart (k + 1)) = 0 :=
    ⟨hdm.2.2.2.2.2.1 _ ⟨hmsle cstar hcDle, le_rfl⟩,
      ⟨(hdm.2.2.2.2.2.2.1 _ ⟨hmsle cstar hcDle, le_rfl⟩).1,
        (hdm.2.2.2.2.2.2.1 _ ⟨hmsle cstar hcDle, le_rfl⟩).2⟩,
      hdm.2.2.2.2.2.2.2.2.2.2.2.1⟩
  obtain ⟨hwhat0, hclock, hdelta, hstretch, hslow38, hlenς, hvert, _, hstretch42, hDrs⟩ :=
    theoremHR_landing_in_W (pde := PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b)
      (K' := K) hD.lw T k hk Cn Cr Cε En hSR hκ βnext Λstar aStar
      run hrun hdress cstar hcDle hzero hfirst hrecA hman htauland
  obtain ⟨hϖ, hgainMS, -⟩ := hexitMS (hmsle cstar hcDle)
  have hρ0 : 0 ≤ T.pl.rho k := by
    unfold Tower.TowerData.rho
    exact div_nonneg (hSR.Aflat_pos k le_rfl).le (hSR.Aflat_pos (k - 1) (by omega)).le
  have hG85 : Real.exp (0.634 * T.pl.rho k ^ (1 / 2 : ℝ)) ≤
      (run cstar).pl.growth (k + 1) ((run cstar).pl.ofSlow k (8 / 5)) :=
    hgainMS.trans (hmono ⟨le_rfl, hmsle cstar hcDle⟩ ⟨hms85, h85t⟩ hms85)
  have hG85pos : 0 < (run cstar).pl.growth (k + 1) ((run cstar).pl.ofSlow k (8 / 5)) :=
    lt_of_lt_of_le (Real.exp_pos _) hG85
  have hgainΛ : 0.634 * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Λstar := by
    rw [hΛid cstar hcDle]; exact (Real.le_log_iff_exp_le hG85pos).2 hG85
  have hΛ' : ((run cstar).pl.P (k + 1)).Λ = Λstar := hsr.lam
  have hexpΛ : Real.exp Λstar ≤ (run cstar).pl.growth (k + 1) ((run cstar).pl.t (k + 1)) := by
    rw [hΛid cstar hcDle, Real.exp_log hG85pos]
    exact hmono ⟨hms85, h85t⟩ ⟨hmsle cstar hcDle, le_rfl⟩ h85t
  have hGposT := hGpos _ ⟨htkle cstar hcDle, le_rfl⟩
  have htkT : T.pl.t k < (run cstar).pl.t (k + 1) := hsr.tD_gt.1.trans hsr.tD_gt.2
  have hcarR : ∀ s ∈ Icc (T.pl.t k) ((run cstar).pl.t (k + 1)), StageCarried Cn T (run cstar) k s :=
    fun s hs ↦ (htupR s hs).2.1
  have hrecR : ∀ s ∈ Icc (T.pl.t k) ((run cstar).pl.t (k + 1)),
      StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T (run cstar) k s :=
        fun s hs ↦ (htupR s hs).1
  have hgrowR : ∀ s ∈ Ioc (T.pl.t k) ((run cstar).pl.t (k + 1)),
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn (run cstar) Cr k s :=
    fun s hs ↦ (hrecR s ⟨hs.1.le, hs.2⟩).2.2.2.2.2.2.1 hs.1
  have hgrowCr := hgrowR _ ⟨htkT, le_rfl⟩
  have hlamR := hlamStar aStar cstar (run cstar) _ hprR
  have hNk1 : (run cstar).pl.N (k + 1) = ((run cstar).pl.P (k + 1)).N := by
    unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
  have hthr : NStar βnext ≤ (run cstar).pl.N (k + 1) := by rw [hNk1]; exact hlamR.1
  have hhab' := hhab hcDle
  have hA4 := manR_budget_s_cyl_3_aux_aflat4 (hD := hD) (c := cstar) (T' := run cstar)
      (t₁ := (run cstar).pl.t (k + 1))
    (hrun := hprR) (hB' := hBrun cstar hcDle) (ts := (run cstar).pl.t (k + 1))
      (hts := ⟨htkle cstar hcDle, le_rfl⟩) (htk := htkT)
    (hcar := hcarR) (hgrow := hgrowR)
  have hburnσ := (chainR_burnin_succ (hD := hD) (c := cstar) (T' := run cstar)
      (t₁ := (run cstar).pl.t (k + 1)) (hrun := hprR)
    (hB' := hBrun cstar hcDle) (ts := (run cstar).pl.t (k + 1)) (hts := ⟨htkle cstar hcDle, le_rfl⟩)
      (hcar := hcarR _ ⟨htkle cstar hcDle, le_rfl⟩)
    (hA4 := hA4)).2
  have hgrowCn := hgrowCnT htkT
  obtain ⟨hchild, hrecCn, hbirth, hramp1⟩ :=
    theoremHR_child K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λstar aStar hD hCrCn
        cstar (run cstar)
    hsr hrecR hgrowCr hgrowCn hsizesCn hthr ⟨by rw [hΛ']; exact hexpΛ, hamp31⟩ hhab' hwpos hburnσ
  have hLanded : (run cstar).LandedR (k + 1) :=
    ⟨by simpa only [Nat.add_sub_cancel] using hramp1,
      by simpa only [Nat.add_sub_cancel] using hbirth⟩
  obtain ⟨hsc, hss, hvs, _⟩ :=
    BoussinesqBlowup.TowerEstimates.TowerData.agrees_scalars T.pl (run cstar).pl k
      hsr.agrees.pl hSR.t_mono
  have htk : (run cstar).pl.t k = T.pl.t k := (hsc k le_rfl).1
  have hlen2 : (run cstar).pl.t (k + 1) - T.pl.t k ≤ 2 := by
    have hσk1 : 316 ≤ T.pl.sigmaFlat (k - 1) := hSR.sigmaFlat_ge_316 (k - 1) (by omega)
    have hς :=
      ((schedule_sizes_ring (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) T Cn k
        hD.state).2.2.2.2.2.2.2.2.2.2 k hk le_rfl).2.1
    have hσpos : 0 < T.pl.sigmaFlat (k - 1) := by linarith
    have hς1 : T.pl.varsigma k ≤ 1.2 / T.pl.sigmaFlat (k - 1) := by
      rw [le_div_iff₀ hσpos, mul_comm]; exact hς
    have hς2 : 1.2 / T.pl.sigmaFlat (k - 1) ≤ 2 := by
      rw [div_le_iff₀ hσpos]; linarith
    linarith [hlenς]
  have hNSt : ∀ j, 1 ≤ j → j ≤ k + 1 → NStar ((run cstar).pl.P j).β ≤ (run cstar).pl.N j := by
    intro j hj1 hjk
    rcases Nat.lt_or_eq_of_le hjk with hlt | rfl
    · rw [(hsc j (by omega)).2.2.1, (hsc j (by omega)).2.2.2.1]; exact hD.thr j hj1 (by omega)
    · rw [hsr.beta]; exact hthr
  have hhalfR : ∀ j, 1 ≤ j → j ≤ k + 1 → (run cstar).gaugeL En j ≤ (run cstar).gaugeL Cn j / 2 :=
    fun j hj1 hjk ↦ hhalf (run cstar) j hj1 hjk (hNSt j hj1 hjk)
  have hland1 : Tower.TowerData.landingFn Tower.flatScheme k (fun _ ↦ (run cstar).pl)
      cstar.D = 0 := by
    cas
  have hslowPark : (37 / 20 : ℝ) ≤ (run cstar).pl.slow k ((run cstar).pl.t (k + 1)) := by
    obtain ⟨ψref, -, -, hexc⟩ := hsr.manoeuvre
    obtain ⟨sv, σv, hsv0, hpre, hat, -, -, hSD⟩ := hexc
    have hof : (run cstar).pl.ofSlow k sv ≤ (run cstar).pl.t (k + 1) := by
      have hslow : (run cstar).pl.slow k ((run cstar).pl.t (k + 1)) =
          (run cstar).pl.varpiS k *
            ((run cstar).pl.t (k + 1) - (run cstar).pl.manStart (k + 1)) := by
        rfl
      unfold Tower.TowerData.ofSlow
      rw [hslow] at hSD
      have hD0 : 0 ≤ cstar.D := le_trans (by rw [Tower.flatScheme.u0_eq]; norm_num) cstar.lo
      have h2 : sv / (run cstar).pl.varpiS k ≤ (run cstar).pl.t (k + 1) -
          (run cstar).pl.manStart (k + 1) := by
        rw [div_le_iff₀ hϖ]; linarith
      linarith
    have h1sv : 1 ≤ sv := hsv sv hsv0 hpre hat hof
    rw [hSD]; linarith [hcI.1]
  have hH1own : ∃ C : ℝ, 0 < C ∧
      2 * C ≤ ((run cstar).pl.P (k + 1)).gauge (Cn ((run cstar).pl.P (k + 1)).β) ∧
      (run cstar).pl.H1m (k + 1) C ((run cstar).pl.t (k + 1)) := by
    obtain ⟨C, hC0, hC2, hH⟩ := hH1
    refine ⟨C, hC0, hC2.trans ?_, hH _ ⟨htkle cstar hcDle, le_rfl⟩⟩
    unfold Layer.LayerParams.gauge
    exact Real.rpow_le_rpow_of_exponent_le
        ((Real.le_log_iff_exp_le (by linarith [Real.exp_pos 1, hlamR.2.2.2.1])).2 hlamR.2.2.2.1)
      (hCrCn _)
  have hrecCPJ : ∀ s ∈ Icc (T.pl.t k) ((run cstar).pl.t (k + 1)),
      Tower.StageCond T.pl (run cstar).pl k s ∧
      StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr (run cstar) k s ∧
      StageJets Cε (run cstar) k s :=
    fun s hs ↦ ⟨(hrecR s hs).1, (hrecR s hs).2.2.1, (hrecR s hs).2.2.2.2.1⟩
  have hrho := manR_sched_aux_rho (c := cstar) (T' := run cstar) (t₁ := (run cstar).pl.t (k + 1))
      (ts := (run cstar).pl.t (k + 1))
    (hD := hD) (hrun := hprR) (hts := ⟨htkle cstar hcDle, le_rfl⟩) (hrec := hrecCPJ)
      (haman := fun _ ↦ hsr.aman)
    (hms := hmsle cstar hcDle)
  have hstrain0 := stage_strain_boundR (hD := hD) (c := cstar) (T' := run cstar)
      (t₁ := (run cstar).pl.t (k + 1)) (hrun := hprR)
    (hreg := hregR) (ts := (run cstar).pl.t (k + 1)) (hts := ⟨htkle cstar hcDle, le_rfl⟩)
    (helapsed := hclassT.elapsed.2) (hrec := hrecCPJ) (hW3 := hstretch42)
      (hψ1 := hψ800.trans (by norm_num))
    (hwin := (hrecR _ ⟨htkle cstar hcDle, le_rfl⟩).2.2.2.2.2.2.2.1)
    (hsweep := by
       rw [min_eq_right (hmsle cstar hcDle)]; exact (hexitMS (hmsle cstar hcDle)).2.2.2.2.2.2.2)
    (hwin0 := hΩwin) (hrho := fun _ ↦ hrho.2)
    (hexit := fun _ ↦ (hrecR _ ⟨htkle cstar hcDle, le_rfl⟩).2.2.2.2.2.2.2.2 (hmsle cstar hcDle))
    (hC7 := fun _ u hu ↦
      abs_le.2 ⟨by linarith [(hdmT (hmsle cstar hcDle)).2.2.2.2.2.2.2.2.1 u hu], ?c7⟩)
    (hkhat := fun u hu ↦ ((hdmT (hmsle cstar hcDle)).2.2.2.2.2.2.1 u hu).1) (hcf := hclassT)
    (hid := fun _ ↦ (hdmT (hmsle cstar hcDle)).2.2.2.2.2.2.2.2.2.2.2)
  case c7 =>
    exact ((htupR u ⟨(hsr.tD_gt.1.le).trans hu.1, hu.2⟩).2.2.2.2.2.2.2.1 hu.1).2.2.2.1
  have hS' := theoremHR_state_next K hK χ₀ hχ η NStar Cr Cd Cn Cε En NEn NCd Nrow Kc b T k βnext
      Λstar aStar hD cstar (run cstar)
    hsr ⟨hexpΛ, hamp31⟩ (hBrun cstar hcDle) hregR hlamR hlen2 hgrowR hhalfR
    hthrEn hthrCd hrecR hcarR hclassT hxcC ⟨hland1, hcI⟩ hslowPark ⟨hclock,
      hdelta, hstretch, hslow38⟩ hthr hchild hrecCn
    hH1own ⟨hwhat0, hlenς, hvert⟩ hstrain0 hbirth ⟨hGposT, by rw [hΛ']; exact hgainΛ⟩ hnodeNext
      hgrowCdT Cring εring HR hCring
  have hh1CrR := theoremH_ring_aux_selected_aux_h1Cr K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k
      βnext Λstar aStar hD cstar (run cstar)
    hsr.agrees.pl hD.h1Cr Cring εring HR hH1 hGpos
  obtain ⟨hdsc, hdss, -, -, -, hdfl, -⟩ :=
    Tower.state_transport_aux_dict T.pl (run cstar).pl k hsr.agrees.pl hk hSR.t_zero hSR.t_mono
  have hSk : (run cstar).State (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cn k :=
    stateR_transport (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b)
      (PDEIface.ofPDE_isLocal g κc Pr K hK χ₀ hχ η b) Cn T (run cstar) k
      hsr.agrees hD.state
  have hSRR : (run cstar).StateRed Cn k := hSk.1
  have htIn1 : (run cstar).pl.tIn (k + 1) = T.pl.t k := by
    unfold Tower.TowerData.tIn; rw [Nat.add_sub_cancel, htk]
  have hEsc := theoremHR_esc_next K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λstar aStar
      hD cstar (run cstar) hsr
    (hS'.1.Aflat_pos (k + 1) le_rfl) hramp1 ⟨by rw [hΛ']; exact hexpΛ, hamp31⟩ ⟨hGposT,
      by rw [hΛ']; exact hgainΛ⟩
    ⟨hclock, hdelta, hstretch, hslow38⟩ Cring εring HR hSRR
  have hβpos : 0 < βnext := lt_of_lt_of_le (by positivity) hD.betafloor
  have hselfR := theoremHR_selfRun (hk := hk) (c := cstar) (T' := run cstar)
      (hSR := hSR) (hrun := hsr)
    (hΛ := ⟨by rw [hΛ']; exact hexpΛ, hamp31⟩) (hpark := hwhat0) (ε := ε) (hε := hε)
      (hover := hover) (hψC := hψCε) (hregε := hregε)
    (hrecε := fun s hs ↦ (htupε s hs).1) (hψ₀le := hψ₀le)
  have hsrSelf : (run cstar).IsStageRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K (run cstar) k
      cstar βnext Λstar aStar :=
    theoremHR_selfRun_aux_stage T (run cstar) k cstar βnext Λstar aStar htk.symm
      (hdss (k + 1) le_rfl).1.symm hsr
  have hpsiR : ∀ j, 1 ≤ j → j + 1 ≤ k + 1 → (run cstar).pl.N j ^ (-(((run cstar).pl.P j).β) / 2) ≤
      (run cstar).pl.psi0 (j + 1) * (run cstar).pl.gaugeJ Cn j := by
    intro j hj1 hjk
    by_cases hjk' : j + 1 ≤ k
    · rw [(hdsc j (by omega)).2.2.1, (hdsc j (by omega)).2.2.2.1,
          (hdsc (j + 1) hjk').2.2.2.2.2.2.2.2.1,
        show (run cstar).pl.gaugeJ Cn j =
          T.pl.gaugeJ Cn
          j by unfold Tower.TowerData.gaugeJ; rw [(hdsc j (by omega)).2.2.1,
                (hdsc j (by omega)).2.2.2.1]]
      exact hD.psi0Floor j hj1 (by omega)
    · have hjk0 : j = k := by omega
      subst hjk0
      obtain ⟨-, -, hAk, -⟩ := manR_sched_aux_windows (c := cstar) (T' := run cstar)
          (t₁ := (run cstar).pl.t (j + 1))
        (ts := (run cstar).pl.t (j + 1)) (hD := hD) (hrun := hprR)
          (hts := ⟨htkle cstar hcDle, le_rfl⟩)
        (hrec := hrecCPJ) (u := (run cstar).pl.manStart (j + 1))
          (hu := ⟨hsr.tD_gt.1.le, hmsle cstar hcDle⟩)
      have hAfk : (run cstar).pl.Aflat j = T.pl.Aflat j := (hdsc j le_rfl).2.2.2.2.1
      have hpa : κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat j) ≤ aStar ∧
          aStar ≤ κc * (Real.exp 0.123 * T.pl.Aflat j) := by
        rw [hsr.aman]; unfold Tower.TowerData.frakAman; rw [← hAfk]
        exact ⟨mul_le_mul_of_nonneg_left hAk.1 hκ.le, mul_le_mul_of_nonneg_left hAk.2 hκ.le⟩
      have hψk : 10 / T.pl.psi0 j ≤ T.pl.gaugeJ Cn j := by
        obtain ⟨R', -, -, Kc', hRH, -⟩ :=
          ((hrecR _ ⟨htkle cstar hcDle, le_rfl⟩).2.2.1 j hk le_rfl).1
        have hG := hRH.gauge.gammaStar
        have hNe := hRH.gauge.N_ge
        have hPj : (run cstar).pl.P j = T.pl.P j := (hdsc j le_rfl).2.2.1
        have hmono : ((run cstar).pl.P j).gauge (Cr ((run cstar).pl.P j).β) ≤
            ((run cstar).pl.P j).gauge (Cn ((run cstar).pl.P j).β) := by
          unfold Layer.LayerParams.gauge
          exact Real.rpow_le_rpow_of_exponent_le
              ((Real.le_log_iff_exp_le (by linarith [Real.exp_pos 1])).2 hNe) (hCrCn _)
        have h10 : 10 / ((run cstar).pl.P j).psi0 ≤
            ((run cstar).pl.P j).gauge (Cn ((run cstar).pl.P j).β) := by
          unfold Layer.LayerParams.gammaStar at hG; exact hG.trans hmono
        unfold Tower.TowerData.psi0 Tower.TowerData.gaugeJ
        rw [show T.pl.N j =
            (T.pl.P j).N by unfold Tower.TowerData.N; rw [ite_eq_right (by omega)], ← hPj]
        exact h10
      have hCn3 : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 3 ≤ Cn β := fun β hβ hβle ↦ by
        have h := hD.cg β hβ hβle; have h8 : (0 : ℝ) < 8 / β := by positivity
        linarith [hCrCn β]
      have hfl := psi0_next_floor_k (hD := hD) (c := cstar) (T' := run cstar)
          (t₁ := (run cstar).pl.t (j + 1)) (hrun := hprR) (hpa := hpa)
        (C := Cn) (hC := hCn3) (hψk := hψk)
      rw [neg_div]; exact hfl
  have hdatumR : ∀ m, 1 ≤ m → m ≤ k + 1 → ‖(run cstar).nodeRel m ((run cstar).pl.t m)‖ ≤
      (run cstar).pl.N m ^ (-2 + 2 * (run cstar).betaL m) * (run cstar).gaugeL Cd m ∧
      |inner ℝ ((run cstar).pl.xi m ((run cstar).pl.t m))
          ((run cstar).nodeRel m ((run cstar).pl.t m))| ≤
        (run cstar).pl.N m ^ (-1 + (run cstar).betaL m) * (run cstar).gaugeL Cd m := by
    intro m hm1 hmk
    rcases Nat.lt_or_eq_of_le hmk with hlt | rfl
    · have hmk' : m ≤ k := by omega
      have htm : (run cstar).pl.t m = T.pl.t m := (hdsc m hmk').1
      have htmle : T.pl.t m ≤ T.pl.t k := hSR.t_mono.monotoneOn (by simpa using hmk') (by simp) hmk'
      have hnr : (run cstar).nodeRel m (T.pl.t m) = T.nodeRel m (T.pl.t m) := by
        unfold TowerData.nodeRel; rw [hsr.agrees.nodes m hmk' _ htmle, hsr.agrees.site _ htmle]
      have hxi : (run cstar).pl.xi m (T.pl.t m) = T.pl.xi m (T.pl.t m) := (hdfl m hmk' _ htmle).2.1
      have hP : (run cstar).pl.P m = T.pl.P m := (hdsc m hmk').2.2.1
      have hN : (run cstar).pl.N m = T.pl.N m := (hdsc m hmk').2.2.2.1
      have hβ : (run cstar).betaL m = T.betaL m := by unfold TowerData.betaL; rw [hP]
      have hg : (run cstar).gaugeL Cd m = T.gaugeL Cd m := by unfold TowerData.gaugeL; rw [hP]
      rw [htm, hnr, hxi, hN, hβ, hg]
      exact hD.datum m hm1 hmk'
    · exact ⟨hgrowCdT.dist _ ⟨by rw [htIn1]; exact htkle cstar hcDle, le_rfl⟩,
          hgrowCdT.phase le_rfl _ ⟨by rw [htIn1]; exact htkle cstar hcDle, le_rfl⟩⟩
  have hH2all : ∀ m, 1 ≤ m → m ≤ k + 1 → (run cstar).pl.H2m m ((run cstar).pl.t (k + 1)) := by
    intro m hm1 hmk
    rcases Nat.lt_or_eq_of_le hmk with hlt | rfl
    · exact hcarT.1.2.2.2.1 m hm1 (by omega)
    · exact hcarT.2.2.2.2.2.2.2.2.1 htkT
  have hburnAll : ∀ m, 1 ≤ m → m ≤ k + 1 → ∀ s ∈ Icc (T.pl.t k) ((run cstar).pl.t (k + 1)),
      ((run cstar).pl.N (m - 1))⁻¹ ≤ 2 / ((run cstar).nbg m s).sigma κc := by
    intro m hm1 hmk s hs
    rcases Nat.lt_or_eq_of_le hmk with hlt | rfl
    · exact (chainR_burnin (hD := hD) (hrun := hprR) (hB' := hBrun cstar hcDle) (hts := hs)
          (hcar := hcarR s hs) (hm := hm1)
        (hmk := by omega)).1.2.2
    · have h := (chainR_burnin_succ (hD := hD) (c := cstar) (T' := run cstar)
          (t₁ := (run cstar).pl.t (k + 1)) (hrun := hprR)
        (hB' := hBrun cstar hcDle) (ts := s) (hts := hs) (hcar := hcarR s hs) (hA4 := hA4)).2
      simpa only [Nat.add_sub_cancel] using h
  have hjetsAll : ∀ i, i ≤ k + 1 → ∀ s ∈ Icc ((run cstar).pl.t i) ((run cstar).pl.t (k + 1)),
      SiteJetBoundsRing (run cstar) ((run cstar).epsJRing Cε) i s := by
    intro i hi s hs
    rcases Nat.lt_or_eq_of_le hi with hlt | rfl
    · have hik : i ≤ k := by omega
      rcases le_or_gt s (T.pl.t k) with hle | hgt
      · have hti : (run cstar).pl.t i = T.pl.t i := (hdsc i hik).1
        exact siteJetBoundsRing_transport T (run cstar) k hsr.agrees hSR.t_mono
            (le_of_eq hSR.t_zero.symm) hk Cε i hik s hle
          (hD.jetsPrefix i hik s ⟨by rw [← hti]; exact hs.1, hle⟩)
      · exact (hrecR s ⟨hgt.le, hs.2⟩).2.2.2.2.1 i hik
    · have hs' : s = (run cstar).pl.t (k + 1) := le_antisymm hs.2 hs.1
      subst hs'
      have hβ : ((run cstar).pl.P (k + 1)).β = βnext := hsr.beta
      have hβle : βnext ≤ 1 / 80 := hβ ▸ ((run cstar).pl.P (k + 1)).β_le
      have hthr' : NStar ((run cstar).pl.P (k + 1)).β ≤ (run cstar).pl.N (k + 1) := by
        rw [hβ]; exact hthr
      have hNkpos : 0 < (run cstar).pl.N (k + 1 - 1) := by
        rw [Nat.add_sub_cancel, (hdsc k le_rfl).2.2.2.1]
        unfold Tower.TowerData.N
        rw [ite_eq_right (by omega)]
        exact Real.exp_pos _
      have hlog4 : 4 ≤ Real.log ((run cstar).pl.N (k + 1)) := by
        rw [hNk1]; linarith [hlamR.2.1, hlogN4 k hk le_rfl]
      have hCr1 : 1 ≤ Cr ((run cstar).pl.P (k + 1)).β := by
        rw [hβ]; have h := hD.cg βnext hβpos hβle; have h8 : (0 : ℝ) < 8 / βnext := by positivity
        linarith
      have hNrow : Nrow ((run cstar).pl.P (k + 1)).β ≤ (run cstar).pl.N (k + 1) := by
        rw [hβ]; exact (hD.nrow βnext hβpos).trans hthr
      have hgn : 0 ≤ (run cstar).gaugeL Cn (k + 1) := by
        unfold TowerData.gaugeL Layer.LayerParams.gauge
        rw [← hNk1]
        exact Real.rpow_nonneg (by linarith) _
      have hhalf' : (run cstar).gaugeL En (k + 1) ≤ (run cstar).gaugeL Cn (k + 1) :=
        (hhalf (run cstar) (k + 1) (by omega) le_rfl hthr').trans (by linarith)
      have hslack' : (run cstar).gaugeL Cn (k + 1) ≤
          (run cstar).pl.N (k + 1) ^ (((run cstar).pl.P (k + 1)).β / 4) :=
        hslackCn (run cstar) (k + 1) (by omega) hthr'
      have hOm : |(run cstar).pl.Omega (k + 1) ((run cstar).pl.t (k + 1))| ≤
          3.3 * (run cstar).pl.sigmaFlat (k + 1) := by
        have h0 : (run cstar).pl.Omega (k + 1) ((run cstar).pl.t (k + 1)) = 0 := by
          unfold Tower.TowerData.Omega; rw [ite_eq_right (by omega), hwhat0]; ring
        rw [h0, abs_zero]; unfold Tower.TowerData.sigmaFlat; positivity
      have htIn1 : (run cstar).pl.tIn (k + 1) ≤ (run cstar).pl.t (k + 1) := by linarith
      have hcore : ∀ u ∈ Icc ((run cstar).pl.tIn (k + 1)) ((run cstar).pl.t (k + 1)),
          HasFDerivAt (run cstar).GamBar (0 : R2 →L[ℝ] ℝ) ((run cstar).xc u) := fun u hu ↦
        chainR_burnin_aux_flat b (run cstar) (hBrun cstar hcDle).GamBar_eq _
          (hregR.siteOK u ⟨(hregR.tIn_nonneg (k + 1) le_rfl).trans hu.1, hu.2⟩)
      have hins : (run cstar).node (k + 1) ((run cstar).pl.tIn (k + 1)) =
          (run cstar).xc ((run cstar).pl.tIn (k + 1)) :=
        hsr.nodeKin.insert (k + 1) (by omega) le_rfl htIn1
      exact row9_jets_at (hR1 := hD.rows.2.1) (hrun := hprR) (hreg := hregR) (m := k + 1)
          (s := (run cstar).pl.t (k + 1)) (hL := hLanded)
        (hm1 := by omega) (hmk := le_rfl) (hst₁ := le_rfl) (hst := hgrowCr.1)
          (hsz := hgrowCr.2 hLanded le_rfl)
        (hnode := ((hrecR _ ⟨htkle cstar hcDle, le_rfl⟩).2.2.2.2.2.1 htkT).2.1)
        (hNrow := hNrow) (hNprev := hNkpos) (hCr1 := hCr1) (hlog4 := hlog4) (Cg := Cn)
          (hCrCg := hCrCn) (hhalf := hhalf')
        (hslack := hslack') (hramp := by simpa only [Nat.add_sub_cancel] using hramp1)
          (htm := le_rfl)
        (hins1 := hnodeNext) (hcore := hcore) (hins := hins) (hOm := hOm)
          (hbirth := by rw [hΛ']; exact hexpΛ) (hW3 := hstretch.1)
  have hselfOv := selfRunR_of_stageRun K hK χ₀ hχ η b Cn T (run cstar) k hSR hD.self cstar βnext
      Λstar aStar hsr hψpos
  exact ⟨hthr, hΛid cstar hcDle, hexpΛ, hamp31, hsr.aman,
    ⟨hlamR.1, hlamR.2.1, hlamR.2.2.1, hlamR.2.2.2.1, hlamR.2.2.2.2.1, hlamR.2.2.2.2.2, hlen2⟩,
    hpsiR, hdatumR, hH2all, hGposT, (by rw [hΛ']; exact hgainΛ), hlenς, hchild,
    (hrecR _ ⟨htkle cstar hcDle, le_rfl⟩).2.2.1, (hrecR _ ⟨htkle cstar hcDle, le_rfl⟩).2.2.2.1, hS',
      hh1CrR, hsrSelf, hselfR, hselfOv, hregR,
    hburnAll, hjetsAll, hEsc, hclock, hdelta, hstretch, hslow38⟩

/-- Open facts of a stage run: the stage PDE, sizes and force of the landed layers, and the base
node, base jet, `LnodeGrow` and distance bounds on the stage. -/
private theorem theoremH_ring_aux_open (pde : PDEIface g κc Pr) (K' : KOp) (Cr Cd Cn Cε En : ℝ → ℝ)
    (T T' : TowerData g κc Pr) (k : ℕ)
    (c : Tower.ControlMember Tower.flatScheme) (βnext Λ a : ℝ)
    (hrun : T.IsStageRun pde K' T' k c βnext Λ a)
    (hrec : ∀ s ∈ Icc (T.pl.t k) (T'.pl.t (k + 1)), StageRecords pde Cr Cε En T T' k s)
    (hcar : ∀ s ∈ Icc (T.pl.t k) (T'.pl.t (k + 1)), StageCarried Cn T T' k s)
    (hgrow : ∀ s ∈ Icc (T.pl.t k) (T'.pl.t (k + 1)),
      T'.LnodeGrow Cd (k + 1) (T'.pl.tIn (k + 1)) s) :
    (∀ t' ∈ Ico (T.pl.t k) (T'.pl.t (k + 1)), ∀ m, m + 1 ≤ k → T'.pl.WindowsB m (T'.pl.tIn m) t') ∧
    (∀ t' ∈ Ico (T.pl.t k) (T'.pl.t (k + 1)), ∀ m, 1 ≤ m → m ≤ k →
      T'.IntervalLRing Cn m (T'.pl.tIn m) t' ∧
      (m + 1 ≤ k → T'.pl.Abandoned m (T'.pl.t (m + 1)) t') ∧
      pde.stagePDE T' Cr m t' ∧ pde.sizes T' Cr m t' ∧ pde.forceOK T' m t') ∧
    (∀ t' ∈ Icc (T.pl.t k) (T'.pl.t (k + 1)),
      T'.Lnode0 Cn 0 t' ∧ T'.LjetsBase Cn 0 t' ∧ T'.LnodeGrow Cd (k + 1) (T'.pl.tIn (k + 1)) t' ∧
      T'.dTot 0 t' ≤ T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t' ht' m hmk
    obtain ⟨hwB, hwC, -⟩ := (hrec t' ⟨ht'.1, ht'.2.le⟩).1
    rcases Nat.lt_or_ge (m + 1) k with hlt | hge
    · exact hwB m (by omega)
    · have hmk' : m + 1 = k := by omega
      have hcore := hwC m hmk'
      refine ⟨hcore, fun u hu hle ↦ ?_⟩
      exfalso
      have : T'.pl.t (m + 2) = T'.pl.t (k + 1) := by rw [show m + 2 = k + 1 by omega]
      linarith [hu.2, ht'.2]
  · intro t' ht' m hm1 hm2
    have htI : t' ∈ Icc (T.pl.t k) (T'.pl.t (k + 1)) := ⟨ht'.1, ht'.2.le⟩
    obtain ⟨hC, -, hP, hS, -⟩ := hrec t' htI
    obtain ⟨hL', hAb⟩ := hC.2.2.1 m hm1 hm2
    obtain ⟨-, hLnode, -, hLjets, -⟩ := hcar t' htI
    have htm : ∀ _ : m + 1 ≤ k, T'.pl.t (m + 1) = T.pl.t (m + 1) :=
      fun hmk ↦ (hrun.agrees.pl.times (m + 1) hmk).1
    exact ⟨⟨hL', hLnode m hm1 hm2, hLjets m hm1 (by omega) (Or.inl hm2)⟩, fun hmk ↦ by
      rw [htm hmk]; exact hAb hmk,
      (hP m hm1 hm2).1, hS m hm1 hm2, (hP m hm1 hm2).2⟩
  · intro t' ht'
    obtain ⟨-, -, -, -, h0, hj, hd, -⟩ := hcar t' ht'
    exact ⟨h0, hj, hgrow t' ht', hd⟩

/-- Inputs of the dressed manoeuvre at landing: positive child slope, `Φ ≥ 1`, positive level after
the manoeuvre start and child slope at most 7 at landing. -/
private theorem theoremH_ring_aux_dressedInputs (pde : PDEIface g κc Pr) (K' : KOp)
    (T T' : TowerData g κc Pr) (k : ℕ)
    (c : Tower.ControlMember Tower.flatScheme) (βnext Λ a t₁ : ℝ)
    (hrun : T.IsStageRun pde K' T' k c βnext Λ a)
    (hexitR : StageExitRing T k T' (T'.pl.t (k + 1)))
    (hdm : DressedManoeuvreRing T' k (T'.pl.t (k + 1)) t₁)
    (hρ : 0 ≤ T.pl.rho k) :
    0 < T'.pl.varpiS k ∧ 0 < T'.pl.psi0 (k + 1) ∧ T'.pl.psi0 (k + 1) ≤ 1 / 800 ∧
    (1 ≤ T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ∧
      0 ≤ T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
        (T'.pl.manStart (k + 1)) ∧
      T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
        (T'.pl.manStart (k + 1)) ≤ 3 / 2) ∧
    (∃ d : ReducedSystem.Dressing, d.IsC1 ∧ (k = 1 → d.InRealizedBigBox) ∧
      (2 ≤ k → d.InRealizedSmallBox) ∧
      ReducedSystem.SolvesDressedRs (T'.pl.psi0 (k + 1)) d (fun s ↦
        T'.pl.tauTilt k (T'.pl.ofSlow k s) / T'.pl.psi0 (k + 1)) (T'.pl.zOf k) 0
        (T'.pl.slow k (T'.pl.t (k + 1)))) ∧
    (∀ u ∈ Icc (T'.pl.manStart (k + 1)) (T'.pl.t (k + 1)),
      (∃ s' ∈ Icc 0 (T'.pl.slow k u),
        overTilt (T'.pl.psi0 (k + 1)) (flatControl s') (T'.pl.childC k (T'.pl.ofSlow k s')) = 1) →
      0 < T'.pl.childC k u) ∧
    1 ≤ (T'.pl.zOf k (T'.pl.slow k (T'.pl.t (k + 1)))).Φ ∧
    (∀ u ∈ Icc (T'.pl.manStart (k + 1)) (T'.pl.t (k + 1)), 0 <
      inner ℝ (perp (T'.pl.xiN (k + 1) u)) (T'.pl.xiN k u)) ∧
    T'.pl.childC k (T'.pl.t (k + 1)) ≤ 7 := by
  have hms : T'.pl.manStart (k + 1) ≤ T'.pl.t (k + 1) := hrun.tD_gt.2.le
  obtain ⟨hψ₀, hψ800, hexit, -⟩ := hexitR
  obtain ⟨hϖ, hgain, -, -, -, hls, -, -⟩ := hexit hms
  have hG1 : 1 ≤ T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) :=
    le_trans (Real.one_le_exp (mul_nonneg (by norm_num) (Real.rpow_nonneg hρ _))) hgain
  obtain ⟨-, -, hfloor, hcap, hlev, -, -, -, -, hdress, hΦ, -⟩ := hdm
  have hψ1 : T'.pl.psi0 (k + 1) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have htan : 0 < Real.tan (T'.pl.psi0 (k + 1)) := Real.tan_pos_of_pos_of_lt_pi_div_two hψ₀ hψ1
  refine ⟨hϖ, hψ₀, hψ800, ⟨hG1, hls.1, hls.2⟩,
    (by obtain ⟨d, hd1, hdb, hds, hdsol, -⟩ := hdress; exact ⟨d, hd1, hdb, hds, hdsol⟩),
      fun u hu hx ↦ lt_of_lt_of_le (div_pos hψ₀ htan) (hfloor u hu hx), ?_, hlev, hcap⟩
  obtain ⟨ψref, -, -, hexc⟩ := hrun.manoeuvre
  obtain ⟨sv, σv, hsv, -, hcross, -, -, hSD⟩ := hexc
  exact hΦ _ ⟨hms, le_rfl⟩ ⟨sv, ⟨hsv.le, by rw [hSD]; linarith [c.pos]⟩, hcross⟩

/-- Theorem H on the ring: from the stage hypotheses and a family of stage runs that keep their
records to the end of the stage, there is a control `c*` whose run lands with the state and
escalation condition of the next stage, the gap `δ_k ∈ [0.175 ψ₀, 0.311 ψ₀]`,
`ψ₀ |ξ_{k+1}| ∈ [3.2, 5.7]` and slow time at most `3.8`. -/
theorem theoremH_ring (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ)
    (Kc : ThrConsts) (b : RingBaseParams g)
    (T : TowerData g κc Pr) (k : ℕ) (βnext : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (CM : ℕ → ℝ)
    (hthr : RingThresholdHyps κc Pr K hK χ₀ hχ η NStar Cr Cn Cε En EnFloor b CM)
    (hhalf : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → j ≤ k + 1 →
      NStar (T'.pl.P j).β ≤ T'.pl.N j →
      T'.gaugeL En j ≤ T'.gaugeL Cn j / 2)
    (hthrEn : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → j ≤ k + 1 → NStar (T'.pl.P j).β ≤
      T'.pl.N j → NEn (T'.pl.P j).β ≤ T'.pl.N j)
    (hthrCd : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → j ≤ k + 1 → NStar (T'.pl.P j).β ≤
      T'.pl.N j → NCd (T'.pl.P j).β ≤ T'.pl.N j)
    (hlogN4 : ∀ j, 1 ≤ j → j ≤ k → 4 ≤ Real.log (T.pl.N j))
    (Λstar : ℝ)
    (hlamStar : ∀ (aPrev' : ℝ) (c : Tower.ControlMember Tower.flatScheme)
      (T' : TowerData g κc Pr) (t₁ : ℝ),
        T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λstar aPrev' t₁ →
        NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
          Real.log ((T'.pl.P (k + 1)).N) ∧
        T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
        Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
      T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β) ∧
      5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N))
    (hfam : ∃ aStar : ℝ, ∃ run : Tower.ControlMember Tower.flatScheme → TowerData g κc Pr,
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
          (run c).pl.manStart (k + 1) ≤ (run c).pl.ofSlow k (8 / 5) ∧ (run c).pl.ofSlow k (8 / 5) ≤
            (run c).pl.t (k + 1) ∧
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
                RInputsRing (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T (run c) b Kc k c βnext Λstar
                aStar s Cn Cε Cring εring ∧
                ∀ m, 1 ≤ m → m ≤ k → 0 < Cring m ∧
                2 * Cring m ≤ ((run c).pl.P m).gauge (Cn ((run c).pl.P m).β)) ∧
              StageExitRing T k (run c) s ∧
              (∀ m, 1 ≤ m → m ≤ k → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes (run c) Cn m s) ∧
              ((run c).pl.manStart (k + 1) ≤ s →
                DressedManoeuvreRing (run c) k s ((run c).pl.t (k + 1))) ∧
              ((run c).pl.manStart (k + 1) ≤ s →
                ∀ s' ∈ Icc 0 ((run c).pl.slow k s), |(run c).pl.realEps1 k s'| ≤ 0.0015 ∧
                |(run c).pl.realEps2 k s'| ≤ 0.0015 ∧ |(run c).pl.realEps3 k s'| ≤ 0.0015 ∧
                |(run c).pl.realLam k s'| ≤ 3.2e-4 ∧ |(run c).pl.realEta k s'| ≤ 1e-10) ∧
              (T.pl.t k < s → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn (run c) Cn k s) ∧
                StageWindowRing T k (run c) s ∧
                (T.pl.t k < s → ∀ t ∈ Icc (T.pl.t k) s,
                  |((run c).nbg (k + 1) s).kappaC t / (κc * (run c).conjFactor (k + 1) t) - 1| ≤
                  1e-6 ∧ |((run c).nbg (k + 1) s).kappaC t| ≤ 2 * κc))) ∧
        (∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) →
                Tower.TowerData.landingFn Tower.flatScheme k (fun c' ↦ (run c').pl) c.D = 0 →
          ∃ ε > 0, T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K (run c) k c βnext Λstar
                aStar ((run c).pl.t (k + 1) + ε) ∧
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
                RInputsRing (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T (run c) b Kc k c βnext Λstar
                aStar s Cn Cε Cring εring ∧
                ∀ m, 1 ≤ m → m ≤ k → 0 < Cring m ∧
                2 * Cring m ≤ ((run c).pl.P m).gauge (Cn ((run c).pl.P m).β)) ∧
              StageExitRing T k (run c) s ∧
              (∀ m, 1 ≤ m → m ≤ k → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes (run c) Cn m s) ∧
              ((run c).pl.manStart (k + 1) ≤ s →
                DressedManoeuvreRing (run c) k s ((run c).pl.t (k + 1) + ε)) ∧
              ((run c).pl.manStart (k + 1) ≤ s →
                ∀ s' ∈ Icc 0 ((run c).pl.slow k s), |(run c).pl.realEps1 k s'| ≤ 0.0015 ∧
                |(run c).pl.realEps2 k s'| ≤ 0.0015 ∧ |(run c).pl.realEps3 k s'| ≤ 0.0015 ∧
                |(run c).pl.realLam k s'| ≤ 3.2e-4 ∧ |(run c).pl.realEta k s'| ≤ 1e-10) ∧
              (T.pl.t k < s → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn (run c) Cn k s) ∧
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
    (hR : ∀ (Λnext aPrevNext : ℝ) (c : Tower.ControlMember Tower.flatScheme)
                (T' : TowerData g κc Pr) (t₁ : ℝ),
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
    ∃ aStar : ℝ, ∃ run : Tower.ControlMember Tower.flatScheme → TowerData g κc Pr,
      (∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) →
                T.IsStageRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K (run c)
                k c βnext Λstar aStar) ∧ (∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) →
                (run c).BaseOKRing Cn b) ∧
      (∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) →
                T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K (run c) k c βnext Λstar
                aStar ((run c).pl.t (k + 1))) ∧
      RunDressedOn (if k = 1 then rbD2 else rsD2) k (fun c ↦ (run c).pl) ∧
      (∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) → ∀ t' ∈ Ico (T.pl.t k) ((run c).pl.t (k + 1)),
        ∀ m, m + 1 ≤ k → (run c).pl.WindowsB m ((run c).pl.tIn m) t') ∧
      (∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) → ∀ t' ∈ Ico (T.pl.t k) ((run c).pl.t (k + 1)),
                ∀ m, 1 ≤ m → m ≤ k →
        (run c).IntervalLRing Cn m ((run c).pl.tIn m) t' ∧
        (m + 1 ≤ k → (run c).pl.Abandoned m ((run c).pl.t (m + 1)) t') ∧
        (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE (run c) Cr m t' ∧
                (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes (run c) Cr m t' ∧
                (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).forceOK (run c) m t') ∧
      (∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) → ∀ t' ∈ Icc (T.pl.t k) ((run c).pl.t (k + 1)),
        (run c).Lnode0 Cn 0 t' ∧ (run c).LjetsBase Cn 0 t' ∧
                (run c).LnodeGrow Cd (k + 1) ((run c).pl.tIn (k + 1)) t' ∧
        (run c).dTot 0 t' ≤ (run c).pl.N 1 ^ (-2 + 2 * (run c).betaL 1) * (run c).gaugeL Cn 1) ∧
      (∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) → ∀ t' ∈ Icc (T.pl.t k) ((run c).pl.t (k + 1)),
                StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T (run c) k t') ∧
      (∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) →
                ∀ s ∈ Icc 0 ((run c).pl.slow k ((run c).pl.t (k + 1))),
        |(run c).pl.realEps1 k s| ≤ 0.0015 ∧ |(run c).pl.realEps2 k s| ≤ 0.0015 ∧
            |(run c).pl.realEps3 k s| ≤ 0.0015 ∧
        |(run c).pl.realLam k s| ≤ 3.2e-4 ∧ |(run c).pl.realEta k s| ≤ 1e-10) ∧
      (∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) → ∃ d : ReducedSystem.Dressing, d.IsC1 ∧
            (k = 1 → d.InRealizedBigBox) ∧ (2 ≤ k → d.InRealizedSmallBox) ∧
        ReducedSystem.SolvesDressedRs ((run c).pl.psi0 (k + 1)) d
          (fun s ↦ (run c).pl.tauTilt k ((run c).pl.ofSlow k s) / (run c).pl.psi0 (k + 1))
            ((run c).pl.zOf k) 0
          ((run c).pl.slow k ((run c).pl.t (k + 1)))) ∧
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
      ContinuousOn (Tower.TowerData.landingFn Tower.flatScheme k (fun c ↦ (run c).pl))
            (Icc Tower.flatScheme.u0 (if k = 1 then rbD2 else rsD2)) ∧
      ∃ cstar : Tower.ControlMember Tower.flatScheme, cstar.D ∈ Icc (1.47 : ℝ) 1.60 ∧
            cstar.D ≤ (if k = 1 then rbD2 else rsD2) ∧
        Tower.TowerData.landingFn Tower.flatScheme k (fun c ↦ (run c).pl) cstar.D = 0 ∧
        (∀ D, Tower.flatScheme.u0 ≤ D → D < cstar.D →
            0 < Tower.TowerData.landingFn Tower.flatScheme k (fun c ↦ (run c).pl) D) ∧
        NStar βnext ≤ (run cstar).pl.N (k + 1) ∧
        Λstar = Real.log ((run cstar).pl.growth (k + 1) ((run cstar).pl.ofSlow k (8 / 5))) ∧
        Real.exp Λstar ≤ (run cstar).pl.growth (k + 1) ((run cstar).pl.t (k + 1)) ∧
        (run cstar).pl.growth (k + 1) ((run cstar).pl.t (k + 1)) *
            ((run cstar).pl.P (k + 1)).thetaSeed ≤ 31 * ((run cstar).pl.P (k + 1)).thetaPark ∧
        aStar = (run cstar).pl.frakAman k ∧
        (NStar βnext ≤ ((run cstar).pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
            Real.log (((run cstar).pl.P (k + 1)).N) ∧
            (run cstar).pl.sigmaFlat k ≤
              ((run cstar).pl.P (k + 1)).N ^ (((run cstar).pl.P (k + 1)).β / 4) ∧
          Real.exp 1 ≤ ((run cstar).pl.P (k + 1)).N ∧
        T.pl.N k ≤ (Real.log (((run cstar).pl.P (k + 1)).N) / (2 * ((run cstar).pl.P (k + 1)).β)) ^
            (4 / (T.pl.P k).β) ∧
        5.07 * ((run cstar).pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤
            Real.log (((run cstar).pl.P (k + 1)).N) ∧ (run cstar).pl.t (k + 1) - T.pl.t k ≤ 2) ∧
        (∀ j, 1 ≤ j → j + 1 ≤ k + 1 → (run cstar).pl.N j ^ (-(((run cstar).pl.P j).β) / 2) ≤
          (run cstar).pl.psi0 (j + 1) * (run cstar).pl.gaugeJ Cn j) ∧
        (∀ m, 1 ≤ m → m ≤ k + 1 → ‖(run cstar).nodeRel m ((run cstar).pl.t m)‖ ≤
          (run cstar).pl.N m ^ (-2 + 2 * (run cstar).betaL m) * (run cstar).gaugeL Cd m ∧
          |inner ℝ ((run cstar).pl.xi m ((run cstar).pl.t m))
              ((run cstar).nodeRel m ((run cstar).pl.t m))| ≤
            (run cstar).pl.N m ^ (-1 + (run cstar).betaL m) * (run cstar).gaugeL Cd m) ∧
        (∀ m, 1 ≤ m → m ≤ k + 1 → (run cstar).pl.H2m m ((run cstar).pl.t (k + 1))) ∧
        0 < (run cstar).pl.growth (k + 1) ((run cstar).pl.t (k + 1)) ∧
        0.634 * T.pl.rho k ^ (1 / 2 : ℝ) ≤ ((run cstar).pl.P (k + 1)).Λ ∧
        (run cstar).pl.t (k + 1) - T.pl.t k ≤ T.pl.varsigma k ∧
        (∀ m, 1 ≤ m → m ≤ k + 1 →
              (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).childBuilt (run cstar) Cr m) ∧
        StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr (run cstar) k
              ((run cstar).pl.t (k + 1)) ∧
              StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr (run cstar) k
              ((run cstar).pl.t (k + 1)) ∧
        (run cstar).State (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cn (k + 1) ∧
        (∀ m, 1 ≤ m → m ≤ k + 1 → ∃ C : ℝ, 0 < C ∧
              2 * C ≤ ((run cstar).pl.P m).gauge (Cr ((run cstar).pl.P m).β) ∧
          (run cstar).pl.H1m m C ((run cstar).pl.t m) ∧
              (run cstar).pl.H1m m (1.05 * C) ((run cstar).pl.t (k + 1))) ∧
        (run cstar).IsStageRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K (run cstar) k cstar βnext
              Λstar aStar ∧ (run cstar).SelfRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K (k + 1) ∧
        (∃ (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ), (run cstar).pl.t k ≤ t₁ ∧
              t₁ < (run cstar).pl.t (k + 1) ∧
          (run cstar).IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K (run cstar) (k - 1) c
              ((run cstar).pl.P k).β ((run cstar).pl.P k).Λ ((run cstar).pl.P k).aPrev t₁ ∧
          (run cstar).RunRegular (k - 1) t₁) ∧
        (run cstar).RunRegular k ((run cstar).pl.t (k + 1)) ∧
        (∀ m, 1 ≤ m → m ≤ k + 1 → ∀ s ∈ Icc (T.pl.t k) ((run cstar).pl.t (k + 1)),
          ((run cstar).pl.N (m - 1))⁻¹ ≤ 2 / ((run cstar).nbg m s).sigma κc) ∧
        (∀ i, i ≤ k + 1 → ∀ s ∈ Icc ((run cstar).pl.t i) ((run cstar).pl.t (k + 1)),
          SiteJetBoundsRing (run cstar) ((run cstar).epsJRing Cε) i s) ∧
        SolutionConstruction.Escalation.Esc NStar κc (run cstar).pl.frakA (run cstar).pl.rho
              (k + 1) βnext ∧
        (run cstar).pl.clock k ((run cstar).pl.t (k + 1)) ∈ Icc (2.12 : ℝ) 2.42 ∧
        (run cstar).pl.delta k ((run cstar).pl.t (k + 1)) ∈
          Icc (0.175 * (run cstar).pl.psi0 (k + 1)) (0.311 * (run cstar).pl.psi0 (k + 1)) ∧
        (run cstar).pl.psi0 (k + 1) * ‖(run cstar).pl.xiN (k + 1) ((run cstar).pl.t (k + 1))‖ ∈
              Icc (3.2 : ℝ) 5.7 ∧
        (run cstar).pl.slow k ((run cstar).pl.t (k + 1)) ≤ 3.8 := by
  have hk : 1 ≤ k := hD.hk
  have hSR : T.StateRed Cn k := hD.state.1
  have hρ0 : 0 ≤ T.pl.rho k := by
    unfold Tower.TowerData.rho
    exact div_nonneg (hSR.Aflat_pos k le_rfl).le (hSR.Aflat_pos (k - 1) (by omega)).le
  obtain ⟨aStar, run, hΛid, hrun, hBrun, huniq, h4a, h4c, hcont⟩ := hfam
  have htk1 : ∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) → T.pl.t k ≤ (run c).pl.t (k + 1) :=
    fun c hcD ↦ ((hrun c hcD).tD_gt.1.trans (hrun c hcD).tD_gt.2).le
  have hmsle : ∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) → (run c).pl.manStart (k + 1) ≤
      (run c).pl.t (k + 1) := fun c hcD ↦ (hrun c hcD).tD_gt.2.le
  have hpr := fun c (hcD : c.D ≤ (if k = 1 then rbD2 else rsD2)) ↦ (h4a c hcD).1
  have hreg := fun c (hcD : c.D ≤ (if k = 1 then rbD2 else rsD2)) ↦ (h4a c hcD).2.1
  have hsvc := fun c (hcD : c.D ≤ (if k = 1 then rbD2 else rsD2)) ↦
      (h4a c hcD).2.2.2.2.2.2.2.2.2.2.2.1
  have htuple := fun c (hcD : c.D ≤ (if k = 1 then rbD2 else rsD2)) ↦
      (h4a c hcD).2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hrec : ∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) →
      ∀ s ∈ Icc (T.pl.t k) ((run c).pl.t (k + 1)),
      StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T (run c) k s :=
        fun c hcD s hs ↦ (htuple c hcD s hs).1
  have hcar : ∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) →
      ∀ s ∈ Icc (T.pl.t k) ((run c).pl.t (k + 1)), StageCarried Cn T (run c) k s :=
    fun c hcD s hs ↦ (htuple c hcD s hs).2.1
  have hgrowCd : ∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) →
      ∀ s ∈ Icc (T.pl.t k) ((run c).pl.t (k + 1)),
      (run c).LnodeGrow Cd (k + 1) ((run c).pl.tIn (k + 1)) s :=
    fun c hcD s hs ↦ (htuple c hcD s hs).2.2.1
  have hexitR : ∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) →
      ∀ s ∈ Icc (T.pl.t k) ((run c).pl.t (k + 1)), StageExitRing T k (run c) s :=
    fun c hcD s hs ↦ (htuple c hcD s hs).2.2.2.2.2.1
  have hdmR : ∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) →
      ∀ s ∈ Icc (T.pl.t k) ((run c).pl.t (k + 1)), (run c).pl.manStart (k + 1) ≤ s →
      DressedManoeuvreRing (run c) k s ((run c).pl.t (k + 1)) :=
        fun c hcD s hs ↦ (htuple c hcD s hs).2.2.2.2.2.2.2.1
  have hboxR := fun c (hcD : c.D ≤ (if k = 1 then rbD2 else rsD2)) s hs ↦
      (htuple c hcD s hs).2.2.2.2.2.2.2.2.1
  have hopen := fun c (hcD : c.D ≤ (if k = 1 then rbD2 else rsD2)) ↦
      theoremH_ring_aux_open (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K Cr Cd Cn Cε En T (run c) k c
      βnext Λstar aStar
    (hrun c hcD) (hrec c hcD) (hcar c hcD) (hgrowCd c hcD)
  have hslot : ∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) →
      ∀ s ∈ Icc 0 ((run c).pl.slow k ((run c).pl.t (k + 1))),
      |(run c).pl.realEps1 k s| ≤ 0.0015 ∧ |(run c).pl.realEps2 k s| ≤ 0.0015 ∧
          |(run c).pl.realEps3 k s| ≤ 0.0015 ∧
      |(run c).pl.realLam k s| ≤ 3.2e-4 ∧ |(run c).pl.realEta k s| ≤ 1e-10 :=
    fun c hcD ↦ hboxR c hcD _ ⟨htk1 c hcD, le_rfl⟩ (hmsle c hcD)
  have hdin := fun c (hcD : c.D ≤ (if k = 1 then rbD2 else rsD2)) ↦
      theoremH_ring_aux_dressedInputs (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T (run c) k c
      βnext Λstar aStar _
    (hrun c hcD) (hexitR c hcD _ ⟨htk1 c hcD, le_rfl⟩)
      (hdmR c hcD _ ⟨htk1 c hcD, le_rfl⟩ (hmsle c hcD)) hρ0
  have hdp : ∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) → ∃ d : ReducedSystem.Dressing, d.IsC1 ∧
      (k = 1 → d.InRealizedBigBox) ∧ (2 ≤ k → d.InRealizedSmallBox) ∧
      ReducedSystem.SolvesDressedRs ((run c).pl.psi0 (k + 1)) d
        (fun s ↦ (run c).pl.tauTilt k ((run c).pl.ofSlow k s) / (run c).pl.psi0 (k + 1))
          ((run c).pl.zOf k) 0
        ((run c).pl.slow k ((run c).pl.t (k + 1))) := fun c hcD ↦ (hdin c hcD).2.2.2.2.1
  have hdress : RunDressedOn (if k = 1 then rbD2 else rsD2) k (fun c ↦ (run c).pl) :=
    theoremHR_runDressed (K := K) (hK := hK) (χ₀ := χ₀) (hχ := hχ) (η := η) (Cn := Cn) (b := b)
      (T := T) (k := k) (βnext := βnext)
      (Λnext := Λstar) (aPrevNext := aStar) hk hSR run hrun hpr hreg (fun c hcD ↦ (hdin c hcD).1)
      (fun c hcD ↦ (hdin c hcD).2.2.1) (fun c hcD ↦ (hdin c hcD).2.2.2.1) hsvc hdp (fun c hcD ↦
        (hdin c hcD).2.2.2.2.2.1)
      (fun c hcD ↦ (hdin c hcD).2.2.2.2.2.2.1)
  refine ⟨aStar, run, hrun, hBrun, hpr, hdress, fun c hcD ↦ (hopen c hcD).1, fun c hcD ↦
      (hopen c hcD).2.1, fun c hcD ↦ (hopen c hcD).2.2,
    hrec, hslot, hdp, huniq, hcont, ?_⟩
  exact theoremH_ring_aux_selected K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b T k
      βnext hD CM hthr
    hhalf hthrEn hthrCd hlogN4 Λstar hlamStar hR aStar run hΛid hrun hBrun huniq h4a
      h4c hcont hdress

set_option maxHeartbeats 800000 in
-- 205789 heartbeats: 17 `norm_num`, 5 `nlinarith`, 11 `omega`; 176-line proof, 11-line statement
/-- The schedule condition `Abs10Sched` extends to stage `k + 2` once layer `k + 1` has landed with
the seed factor 31 and the scheduled steering. -/
theorem abs10_extend_ring (pde : PDEIface g κc Pr) (Cn Cε : ℝ → ℝ) (T : TowerData g κc Pr)
    (k : ℕ) (hk : 1 ≤ k)
    (hS : T.State pde Cn (k + 1)) (h : T.pl.Abs10Sched Cε (k + 1))
    (hN : Tower.NthrAbs (T.pl.P (k + 1)).β (Cε (T.pl.P (k + 1)).β) ≤ T.pl.N (k + 1))
    (hlam : Real.exp (T.pl.P (k + 1)).Λ ≤ T.pl.growth (k + 1) (T.pl.t (k + 1)) ∧
      T.pl.growth (k + 1) (T.pl.t (k + 1)) * (T.pl.P (k + 1)).thetaSeed ≤
        31 * (T.pl.P (k + 1)).thetaPark)
    (hgain : 0.634 * T.pl.rho k ^ (1 / 2 : ℝ) ≤ (T.pl.P (k + 1)).Λ)
    (hβfloor : (2 : ℝ) ^ (-((k : ℝ) - 1)) / 80 ≤ (T.pl.P (k + 1)).β)
    (hsched : (T.pl.P (k + 1)).steer = T.pl.steerSched (k + 1)) (hκ : 0 < κc) :
    T.pl.Abs10Sched Cε (k + 2) := by
  have hlam32 : T.pl.growth (k + 1) (T.pl.t (k + 1)) * (T.pl.P (k + 1)).thetaSeed ≤
      32 * (T.pl.P (k + 1)).thetaPark := by
    have h0 : 0 ≤ (T.pl.P (k + 1)).thetaPark := by
      unfold LayerParams.thetaPark
      exact Real.rpow_nonneg (by unfold LayerParams.N; exact (Real.exp_pos _).le) _
    have h1 := hlam.2
    linarith
  have hερ : T.pl.epsJ Cε (k + 1) * T.pl.rho (k + 1) ≤ 1.2e-13 :=
    (growing_H2strict_ring_s_asm_2_aux_lcbRho pde Cn Cε T k hk hS hN hlam32 hsched hκ).trans
      (by norm_num)
  obtain ⟨hSR, -⟩ := hS
  set p : LayerParams := T.pl.P (k + 1) with hp
  set β : ℝ := p.β with hβdef
  set N : ℝ := p.N with hNdef
  clear_value p β N
  set m0r : ℝ := (p.m0 : ℝ) with hm0r
  clear_value m0r
  have hm0r0 : 0 ≤ m0r := by rw [hm0r]; exact Nat.cast_nonneg _
  have hβ0 : 0 < β := by rw [hβdef]; exact p.β_pos
  have hβ1 : β ≤ 1 / 80 := by rw [hβdef]; exact p.β_le
  have hNk : T.pl.N (k + 1) = N := by rw [hNdef, hp]; simp [Tower.TowerData.N]
  rw [hNk] at hN
  obtain ⟨hNe, -, hthr⟩ := Tower.nthrAbs_spec β (Cε β) N hN hβ0 hβ1
  have hNpos : 0 < N := (Real.exp_pos 1).trans_le hNe
  set L : ℝ := Real.log N with hLdef
  clear_value L
  have hL1 : 1 ≤ L := by rw [hLdef, ← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hNe
  set Q : ℝ := N ^ (-(β / 2)) * L ^ (Cε β) * (L / β) ^ 2 with hQ
  clear_value Q
  have hε : T.pl.epsJ Cε (k + 1) = N ^ (-(3 * β / 2)) * L ^ (Cε β) := by
    unfold Tower.TowerData.epsJ Tower.TowerData.gaugeJ
    rw [ite_eq_right (Nat.succ_ne_zero k), hNk, ← hp, ← hβdef, ← hLdef]
  have hε0 : 0 ≤ T.pl.epsJ Cε (k + 1) := by rw [hε]; positivity
  have hsplitN : N ^ (-(3 * β / 2)) = N ^ (-β) * N ^ (-(β / 2)) := by
    rw [← Real.rpow_add hNpos]; congr 1; ring
  have hεβ : T.pl.epsJ Cε (k + 1) ≤ N ^ (-β) * β ^ 2 := by
    have h1 : T.pl.epsJ Cε (k + 1) = N ^ (-β) * β ^ 2 * (Q / L ^ 2) := by
      rw [hε, hsplitN, hQ]; field_simp
    rw [h1]
    have h2 : Q / L ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have h3 : 0 ≤ N ^ (-β) * β ^ 2 := by positivity
    nlinarith
  have hframe : ∀ a : ℝ, ‖frameE2 a‖ = 1 := fun a ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hc : frameE2 a 0 = -Real.sin a ∧ frameE2 a 1 = Real.cos a := by
      constructor <;> simp [frameE2, e]
    rw [hc.1, hc.2, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        Real.sin_sq_add_cos_sq, Real.sqrt_one]
  have hA0 : T.pl.Aflat 0 = T.pl.base.A0 := by
    unfold Tower.TowerData.Aflat Tower.TowerData.Agrad Tower.TowerData.Theta Tower.TowerData.xi
        Tower.TowerData.N
        Tower.TowerData.xiN
    simp only [ite_true, norm_smul, hframe, mul_one, Real.norm_eq_abs, Tower.BaseParams.Theta0]
    rw [abs_neg, abs_div, abs_of_pos T.pl.base.N0_pos,
        abs_of_pos (lt_of_lt_of_le one_pos T.pl.base.A0_ge),
      div_mul_cancel₀ _ T.pl.base.N0_pos.ne']
  have hAind : ∀ i, i ≤ k + 1 → (1e10 : ℝ) ^ i * T.pl.base.A0 ≤ T.pl.Aflat i := by
    intro i
    induction i with
    | zero => intro _; rw [hA0]; simp
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hpos : 0 < T.pl.Aflat i := hSR.Aflat_pos i (by omega)
      have hrho : (1e10 : ℝ) ≤ T.pl.rho (i + 1) := hSR.S7_rho (i + 1) (by omega) hi
      have heq : T.pl.Aflat (i + 1) = T.pl.rho (i + 1) * T.pl.Aflat i := by
        unfold Tower.TowerData.rho; rw [Nat.add_sub_cancel, div_mul_cancel₀ _ hpos.ne']
      rw [heq, pow_succ]
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1e10 by norm_num) i]
  have hfrakA : ∀ i, i ≤ k + 1 → (1e5 : ℝ) * (1e10 : ℝ) ^ i ≤ T.pl.frakA i := by
    intro i hi
    unfold Tower.TowerData.frakA
    have h1 := hAind i hi
    have h2 : (1e5 : ℝ) ≤ κc * T.pl.base.A0 := hSR.S7_base
    calc (1e5 : ℝ) * (1e10 : ℝ) ^ i ≤ (κc * T.pl.base.A0) * (1e10 : ℝ) ^ i :=
          mul_le_mul_of_nonneg_right h2 (pow_nonneg (by norm_num) i)
      _ = κc * ((1e10 : ℝ) ^ i * T.pl.base.A0) := by ring
      _ ≤ κc * T.pl.Aflat i := mul_le_mul_of_nonneg_left h1 hκ.le
  have hfrakA1 : ∀ i, i ≤ k + 1 → (1 : ℝ) ≤ T.pl.frakA i := fun i hi ↦
    le_trans
      (by have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 1e10 by norm_num)
           (Nat.zero_le i); simp at this; nlinarith)
      (hfrakA i hi)
  have hfrakApos : ∀ i, i ≤ k + 1 → 0 < T.pl.frakA i :=
    fun i hi ↦ lt_of_lt_of_le one_pos (hfrakA1 i hi)
  have hm0β : m0r + β ≤ 1 / (4 * β) := by
    have h1 : m0r ≤ 1 / (8 * β) := by
      rw [hm0r]
      unfold LayerParams.m0
      rw [← hβdef]
      have hfl : ((Nat.floor (1 / (8 * β)) - 10 : ℕ) : ℝ) ≤ (Nat.floor (1 / (8 * β)) : ℝ) := by
        norm_num
      exact hfl.trans (Nat.floor_le (by have := hβ0; positivity))
    have h2 : β ≤ 1 / (8 * β) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have h3 : 1 / (8 * β) + 1 / (8 * β) = 1 / (4 * β) := by field_simp; ring
    linarith
  have hm0pos : 0 < m0r + β := by linarith only [hm0r0, hβ0]
  have hΛL : p.Λ = (m0r + β) * L := by
    rw [hLdef, hNdef]; unfold LayerParams.N; rw [Real.log_exp, ← hβdef, ← hm0r]; field_simp
  have hρkpos : 0 < T.pl.rho k := lt_of_lt_of_le (by norm_num) (hSR.S7_rho k hk (by omega))
  have hΛ0 : 0 ≤ p.Λ := le_trans (mul_nonneg (by norm_num) (Real.rpow_nonneg hρkpos.le _)) hgain
  have hρnewpos : 0 < T.pl.rho (k + 1) :=
    lt_of_lt_of_le (by norm_num) (hSR.S7_rho (k + 1) (by omega) le_rfl)
  have hψS : T.pl.psi0Sched (k + 2) = 55.2 * T.pl.rho (k + 1) ^ (-(1 / 2 : ℝ)) := by
    unfold Tower.TowerData.psi0Sched Tower.TowerData.steerSched Tower.Schedule.steerR
    rw [ite_eq_right (by omega), show k + 2 - 1 = k + 1 by omega]
    have hF' := hfrakApos (k + 1) le_rfl
    calc 55.2 * T.pl.frakA (k + 1) ^ (1 / 3 : ℝ) * T.pl.rho (k + 1) ^ (-(1 / 2 : ℝ)) *
          T.pl.frakA (k + 1) ^ (-(1 / 3 : ℝ))
        = 55.2 * T.pl.rho (k + 1) ^ (-(1 / 2 : ℝ)) *
          (T.pl.frakA (k + 1) ^ (1 / 3 : ℝ) * T.pl.frakA (k + 1) ^ (-(1 / 3 : ℝ))) := by ring
      _ = 55.2 * T.pl.rho (k + 1) ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add hF']; norm_num
  have hclauseA : T.pl.epsJ Cε (k + 1) ≤
      2.7e-4 * (Real.exp (-0.05) * T.pl.psi0Sched (k + 2)) ^ 2 := by
    rw [hψS]
    have hsq : (T.pl.rho (k + 1) ^ (-(1 / 2 : ℝ))) ^ 2 = (T.pl.rho (k + 1))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hρnewpos.le]; norm_num [Real.rpow_neg_one]
    have hexp : (0.95 : ℝ) ≤ Real.exp (-0.05) := by cega
    have hrhs : 2.7e-4 * (0.95 * 55.2) ^ 2 * (T.pl.rho (k + 1))⁻¹ ≤
        2.7e-4 * (Real.exp (-0.05) * (55.2 * T.pl.rho (k + 1) ^ (-(1 / 2 : ℝ)))) ^ 2 := by
      rw [show (Real.exp (-0.05) * (55.2 * T.pl.rho (k + 1) ^ (-(1 / 2 : ℝ)))) ^ 2 =
        (Real.exp (-0.05) * 55.2) ^ 2 * (T.pl.rho (k + 1) ^ (-(1 / 2 : ℝ))) ^ 2 by ring, hsq]
      have hinv : 0 ≤ (T.pl.rho (k + 1))⁻¹ := inv_nonneg.2 hρnewpos.le
      have h1 : (0.95 * 55.2 : ℝ) ^ 2 ≤ (Real.exp (-0.05) * 55.2) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) (by linarith only [hexp]) 2
      have h2 := mul_le_mul_of_nonneg_right h1 hinv
      linarith only [h2]
    refine le_trans ?_ hrhs
    rw [← div_eq_mul_inv, le_div_iff₀ hρnewpos]
    norm_num; linarith only [hερ]
  have hNβexp : N ^ (-β) = Real.exp (-(β * L)) := by
    rw [Real.rpow_def_of_pos hNpos, hLdef]; ring_nf
  have hβL : 12 * (k : ℝ) ≤ β * L :=
    Tower.abs10_extend_aux_betaL T.pl k hk hSR.toStateCore β L p.Λ m0r hβ0 hm0pos hm0β hΛ0 hΛL hgain
    hβfloor (hfrakA (k - 1) (by omega)) (hfrakA1 (k - 1) (by omega))
  have hclauseB : T.pl.epsJ Cε (k + 1) ≤ 1e-8 * (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) + 1)) := by
    have hexp12 : (150000 : ℝ) ≤ Real.exp 12 := by cega
    have hek : (150000 : ℝ) ^ k ≤ Real.exp (β * L) := by
      calc (150000 : ℝ) ^ k ≤ (Real.exp 12) ^ k := pow_le_pow_left₀ (by norm_num) hexp12 k
        _ = Real.exp (12 * k) := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ Real.exp (β * L) := Real.exp_le_exp.2 hβL
    rw [show (((k + 1 : ℕ) : ℝ) + 1) = ((k + 2 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_neg (by norm_num), Real.rpow_natCast]
    have hβsq2 : β ^ 2 ≤ 1 / 6400 := by cega
    have h1 : T.pl.epsJ Cε (k + 1) ≤ ((150000 : ℝ) ^ k)⁻¹ * (1 / 6400) := by
      refine hεβ.trans ?_
      rw [hNβexp]
      have hexpinv : Real.exp (-(β * L)) ≤ ((150000 : ℝ) ^ k)⁻¹ := by
        rw [Real.exp_neg]; exact inv_anti₀ (by positivity) hek
      exact mul_le_mul hexpinv hβsq2 (sq_nonneg β) (by positivity)
    refine h1.trans ?_
    have hfin : (2 : ℝ) ^ (k + 2) ≤ 6.4e-5 * (150000 : ℝ) ^ k := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hj : (2 : ℝ) ^ j ≤ (150000 : ℝ) ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
      have hj0 : 0 ≤ (150000 : ℝ) ^ j := by positivity
      calc (2 : ℝ) ^ (j + 1 + 2) = 8 * 2 ^ j := by ring
        _ ≤ 8 * (150000 : ℝ) ^ j := by linarith only [hj]
        _ ≤ 9.6 * (150000 : ℝ) ^ j := by linarith only [hj0]
        _ = 6.4e-5 * (150000 : ℝ) ^ (j + 1) := by ring
    have eL : ((150000 : ℝ) ^ k)⁻¹ * (1 / 6400) = 1 / (6400 * 150000 ^ k) := by norm_num
    have eR : 1e-8 * ((2 : ℝ) ^ (k + 2))⁻¹ = 1e-8 / 2 ^ (k + 2) := by rw [div_eq_mul_inv]
    rw [eL, eR, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hfin]
  obtain ⟨hA, hB⟩ := h
  have hA' : ∀ j, j + 1 ≤ k + 2 → 0 ≤ T.pl.epsJ Cε j ∧
      T.pl.epsJ Cε j ≤ 2.7e-4 * (Real.exp (-0.05) * T.pl.psi0Sched (j + 1)) ^ 2 := by
    grind
  have hB' : ∀ j, j + 1 ≤ k + 2 → T.pl.epsJ Cε j ≤ 1e-8 * (2 : ℝ) ^ (-((j : ℝ) + 1)) := by
    intro j hj
    by_cases hjk : j = k + 1
    · rw [hjk]; exact hclauseB
    · exact hB j (by omega)
  exact ⟨hA', hB'⟩

end Main
end Tower
end EulerBlowup.Ring
