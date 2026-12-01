/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.Bridge

public import AffineCore.Skeleton.Leaves.R05Export
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Closing a stage: the lower instances

The closing argument of Lemma S at a stage `m` instantiates the closed statements of the steps
(`StepG*Closed`, `StepB*Closed`, `SteerPrescriptionStatement`, and Lemmas 4.13 and 4.14 as
`OldStrain*Statement` and `SteerReduction*Statement`) on the family readouts of stage `m`.
`StepRows` bundles the closed statements, `FamAt d m` their instances at every kick
`lam ∈ [0, lamMax]`, and `LowerAt d m` adds the closure statement. The first lemmas extract, for
leaf data in standing, the facts these instances need: `hypH` at every stage up to `j + 1`,
`NoDefault` for the stages below, and the stage index on the windows.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace CloseInstances

open Leaves StageAnalysis

/-- For leaf data in standing, the induction hypothesis `hypH` holds at the readout stage
`j + 1`. -/
theorem hypH_top (d : LeafData) (hst : GenStanding d) :
    hypH d.W d.L d.P d.eps d.epsS d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k) (d.j + 1) := by
  refine ⟨?_, hst.hExtra⟩
  rw [← hst.hCdef]
  exact hst.hH

/-- For leaf data in standing, `hypH` holds at every readout stage `2 ≤ m ≤ j + 1`. -/
theorem hypH_at (d : LeafData) (hst : GenStanding d) {m : ℕ} (hm : 2 ≤ m) (hmj : m ≤ d.j + 1) :
    hypH d.W d.L d.P d.eps d.epsS d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k) m := by
  rcases Nat.lt_or_ge m (d.j + 1) with hlt | hge
  · exact hst.hHbelow m hm (by omega)
  · have : m = d.j + 1 := le_antisymm hmj hge
    rw [this]
    exact hypH_top d hst

/-- For leaf data in standing with the stage conclusions at stage `j`, no step of any stage `n ≤ j`
falls back to a default. -/
theorem noDefault_at (d : LeafData) (hst : GenStanding d) {R : LeafData → StageBoxLists}
    (hC : Protocol.StageSetup.StageConclusions d.pd.pr d.pd.th
      (Protocol.Readout.stageSetup d.pd d.j)
      ((R d).runData d.pd d.j)) {n : ℕ} (hn : n ≤ d.j) :
    Protocol.StageSetup.NoDefault d.pd.pr d.pd.th (Protocol.Readout.stageSetup d.pd n) := by
  rcases Nat.lt_or_ge n d.j with hlt | hge
  · exact hst.noDefaultBelow n hlt
  · have : n = d.j := le_antisymm hn hge
    rw [this]
    exact hC.noDefault

/-- For leaf data in standing, on `[tIn m, tB m)` of readout stage `m ≤ j + 1` the stage index is
`m - 1`. -/
theorem idx0_at (d : LeafData) (hst : GenStanding d) {m : ℕ} (hm : 1 ≤ m) (hmj : m ≤ d.j + 1) :
    ∀ t ∈ Ico ((Protocol.readout d.W d.P d.N1 d.k).tIn m)
      ((Protocol.readout d.W d.P d.N1 d.k).tB m),
      Protocol.Readout.stageIndex d.pd t = m - 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  intro t ht
  have h := (hst.idx n (by omega)).1 t (by
    rw [Bridge.readout_tIn_succ, Bridge.readout_tB_succ] at ht
    exact ht)
  rw [Nat.add_sub_cancel]
  exact h

/-- For leaf data in standing, at `tIn m` the stage index is `m - 1`. -/
theorem idxIn_at (d : LeafData) (hst : GenStanding d) {m : ℕ} (hm : 1 ≤ m) (hmj : m ≤ d.j + 1) :
    Protocol.Readout.stageIndex d.pd ((Protocol.readout d.W d.P d.N1 d.k).tIn m) = m - 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [Bridge.readout_tIn_succ, Nat.add_sub_cancel]
  exact (hst.idx n (by omega)).2

/-- The stage conclusions at stage `j` give `NoDefault` for the top stage. -/
theorem noDefault_top (d : LeafData) {R : LeafData → StageBoxLists}
    (hC : Protocol.StageSetup.StageConclusions d.pd.pr d.pd.th
      (Protocol.Readout.stageSetup d.pd d.j)
      ((R d).runData d.pd d.j)) :
    Protocol.StageSetup.NoDefault d.pd.pr d.pd.th
      (Protocol.Readout.stageSetup d.pd (d.j + 1 - 1)) := by
  rw [Nat.add_sub_cancel]
  exact hC.noDefault

/-- If the stage index at `tIn (j + 1)` is `j + 1`, it is also `j + 1` at the readout time
`tB (j + 1)`. -/
theorem idxB_top (d : LeafData)
    (hidxB : Protocol.Readout.stageIndex d.pd (Protocol.Readout.tIn d.pd (d.j + 1)) = d.j + 1) :
    Protocol.Readout.stageIndex d.pd ((Protocol.readout d.W d.P d.N1 d.k).tB (d.j + 1)) =
      d.j + 1 := by
  cas

/-- For leaf data in standing, at `tB m` with `m ≤ j` the stage index is `m`. -/
theorem idxB_below (d : LeafData) (hst : GenStanding d) {m : ℕ} (hm : 1 ≤ m) (hmj : m ≤ d.j) :
    Protocol.Readout.stageIndex d.pd ((Protocol.readout d.W d.P d.N1 d.k).tB m) = m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [Bridge.readout_tB_succ]
  exact (hst.idx (n + 1) (by omega)).2

/-- For leaf data in standing, on the hold window `[tB (m - 1), tA m]` the stage index is
`m - 1`. -/
theorem idx_hold (d : LeafData) (hst : GenStanding d) {m : ℕ} (hm : 2 ≤ m) (hmj : m ≤ d.j + 1)
    (hAB : (Protocol.readout d.W d.P d.N1 d.k).tA m < (Protocol.readout d.W d.P d.N1 d.k).tB m) :
    ∀ t ∈ Icc ((Protocol.readout d.W d.P d.N1 d.k).tB (m - 1))
      ((Protocol.readout d.W d.P d.N1 d.k).tA (m - 1 + 1)),
      Protocol.Readout.stageIndex d.pd t = m - 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  intro t ht
  rw [show n + 2 - 1 = n + 1 from rfl] at ht ⊢
  have hI := idx0_at d hst (m := n + 2) (by omega) hmj t
    ⟨by rw [← Bridge.readout_tB_eq_tIn_succ]; exact ht.1, lt_of_le_of_lt ht.2 hAB⟩
  exact hI

/-- The closed statements of the steps that a stage closure instantiates: growth, blend and steer
steps and Lemmas 4.13 and 4.14 with their model and sign parts. -/
structure StepRows : Prop where
  /-- Under the closed statement hypotheses, every admissible family has growth identities,
  boxes, hit and reach estimates, and the drift, coefficient, tracking and top-pair bounds. -/
  stepG : GrowthStepStatement
  /-- Under the closed statement hypotheses, every admissible family has blend control of the
  previous layer, drift, slope tracking and initial steer data. -/
  stepB : BlendStepStatement
  /-- Under the closed statement hypotheses, every admissible family has decreasing relative
  tilt, a flat layer below, φ_m = ϑ_m and E₁ ≥ 0 during growth. -/
  stepGexact : GrowthExactStatement
  /-- Under the closed statement hypotheses, every admissible family has explicit growth
  coefficient and slope-ratio bands, negative top amplitudes and increasing temperature
  magnitude. -/
  stepGbox : GrowthBoxStatement
  /-- Under the closed statement hypotheses, every admissible family has the growth hit-time
  upper bound, completion of the ramp and the stage bound CS/σ_{m-2}. -/
  stepGhitbox : GrowthHitBoxStatement
  /-- Under the closed statement hypotheses, every admissible family has positive initial
  amplitude, the exact hit target N_m^(β-1) and a hit before tIn+CS/σ_{m-2}. -/
  stepGreach : GrowthReachStatement
  /-- Under the closed statement hypotheses, every admissible family has negative top
  temperature and vorticity with |Ω_m| ≤ (1+kTopPair εs) N_m P_m/σ_{m-1}. -/
  stepGtop : GrowthTopPairStatement
  /-- Under the closed statement hypotheses, every admissible family has blend drift and
  previous-layer bounds, explicit growing-mode tracking bands and initial steer data. -/
  stepBbox : BlendBoxStatement
  /-- Under the closed statement hypotheses, every admissible family has the blend logarithmic
  gain at tOne within kBlendGain εs of one. -/
  stepBgain : BlendGainStatement
  /-- Under the closed statement hypotheses, every admissible family has negative top
  temperature and vorticity with the kTopPair εs vorticity bound during blend. -/
  stepBtopPair : BlendTopPairStatement
  /-- Under the closed statement hypotheses, every admissible family has the steer prescription
  ζ_{m,0} = ZsteerAt, its angular identities and b_m = N_m ZsteerAt. -/
  stepS : SteerPrescriptionStatement
  /-- Under the closed run hypotheses, old-layer tilts add, older polar angles are negative, and
  ψ stays in (1±ε)s_*. -/
  oldStrain_a : OldStrainAnglesStatement
  /-- Under the closed run hypotheses, the E₁, E₂, E₃, strain sums, old projected gradient and
  blend forcing satisfy the letter bounds. -/
  oldStrain_b : OldStrainErrorsStatement
  /-- Under the closed run hypotheses, older vorticity rates are nonnegative and the growth,
  log-length and strain-difference coefficients satisfy the letter bounds. -/
  oldStrain_c : OldStrainCoeffsStatement
  /-- Under the closed run hypotheses, older vorticities, log lengths, amplitudes and gradient
  ratios have controlled drift, with tilt and vertical-component floors. -/
  oldStrain_d : OldStrainDriftStatement
  /-- For every real kick under the closed run hypotheses, the normalized angles, covector
  length, vorticity, slope and log amplitude satisfy the steer reduction. -/
  steerReduction : SteerReductionStatement
  /-- Under the closed kick hypotheses, the read-off steer model has error
  (1+kRed+kChi1+kW0+kV0) εs. -/
  model : SteerReductionModelStatement
  /-- Under the closed kick hypotheses, top temperature is negative, slope is positive in the
  first clock unit and normalized slope is at least -cLam H₂(1+kRed εs). -/
  signs : SteerReductionSignsStatement

/-- The instances of the step statements at readout stage `m` on `familyReadout` for every kick in
`[0, lamMax]` (or every kick for the steer, Lemma 4.14 and its parts) and every time. -/
structure FamAt (d : LeafData) (m : ℕ) : Prop where

  /-- At readout stage m, for each kick in [0, lamMax], the conditional step gives growth
  identities, boxes, hit and reach estimates, and the drift, coefficient, tracking and
  top-pair bounds at every t′. -/
  stepG : ∀ lam : ℝ, lam ∈ Icc 0 ((Protocol.readout d.W d.P d.N1 d.k).lamMax d.P d.N1 d.k m) →
    ∀ t' : ℝ,
    GrowthStep d.W d.L d.P d.eps d.epsS d.N1 d.k (Protocol.familyReadout d.W d.P d.N1 d.k m lam) m
        t'

  /-- At readout stage m, for each kick in [0, lamMax], the conditional step gives blend control
  of the previous layer, drift, slope tracking and initial steer data at every t′. -/
  stepB : ∀ lam : ℝ, lam ∈ Icc 0 ((Protocol.readout d.W d.P d.N1 d.k).lamMax d.P d.N1 d.k m) →
    ∀ t' : ℝ,
    BlendStep d.W d.L d.P d.eps d.epsS d.N1 d.k (Protocol.familyReadout d.W d.P d.N1 d.k m lam) m t'

  /-- At readout stage m, for each kick in [0, lamMax], the conditional step gives decreasing
  relative tilt, a flat layer below, φ_m = ϑ_m and E₁ ≥ 0 during growth at every t′. -/
  stepGexact : ∀ lam : ℝ, lam ∈ Icc 0 ((Protocol.readout d.W d.P d.N1 d.k).lamMax d.P d.N1 d.k m) →
    ∀ t' : ℝ,
    GrowthExact d.W d.L d.P d.eps d.epsS d.N1 d.k
      (Protocol.familyReadout d.W d.P d.N1 d.k m lam) m t'

  /-- At readout stage m, for each kick in [0, lamMax], the conditional step gives explicit
  growth coefficient and slope-ratio bands, negative top amplitudes and increasing
  temperature magnitude at every t′. -/
  stepGbox : ∀ lam : ℝ, lam ∈ Icc 0 ((Protocol.readout d.W d.P d.N1 d.k).lamMax d.P d.N1 d.k m) →
    ∀ t' : ℝ,
    GrowthBox d.W d.L d.P d.eps d.epsS d.N1 d.k (Protocol.familyReadout d.W d.P d.N1 d.k m lam) m t'

  /-- At readout stage m, for each kick in [0, lamMax], the conditional step gives the growth
  hit-time upper bound, completion of the ramp and the stage bound CS/σ_{m-2}. -/
  stepGhitbox : ∀ lam : ℝ, lam ∈ Icc 0 ((Protocol.readout d.W d.P d.N1 d.k).lamMax d.P d.N1 d.k m) →
    GrowthHitBox d.W d.L d.P d.eps d.epsS d.N1 d.k
      (Protocol.familyReadout d.W d.P d.N1 d.k m lam) m

  /-- At readout stage m, for each kick in [0, lamMax], the conditional step gives positive
  initial amplitude, the exact hit target N_m^(β-1) and a hit before tIn+CS/σ_{m-2}. -/
  stepGreach : ∀ lam : ℝ, lam ∈ Icc 0 ((Protocol.readout d.W d.P d.N1 d.k).lamMax d.P d.N1 d.k m) →
    GrowthReach d.W d.L d.P d.eps d.epsS d.N1 d.k (Protocol.familyReadout d.W d.P d.N1 d.k m lam) m

  /-- At readout stage m, for each kick in [0, lamMax], the conditional step gives negative top
  temperature and vorticity with |Ω_m| ≤ (1+kTopPair εs) N_m P_m/σ_{m-1} at every t′. -/
  stepGtop : ∀ lam : ℝ, lam ∈ Icc 0 ((Protocol.readout d.W d.P d.N1 d.k).lamMax d.P d.N1 d.k m) →
    ∀ t' : ℝ,
    GrowthTopPair d.W d.L d.P d.eps d.epsS d.N1 d.k (Protocol.familyReadout d.W d.P d.N1 d.k m lam)
        m t'

  /-- At readout stage m, for each kick in [0, lamMax], the conditional step gives blend drift
  and previous-layer bounds, explicit growing-mode tracking bands and initial steer data at
  every t′. -/
  stepBbox : ∀ lam : ℝ, lam ∈ Icc 0 ((Protocol.readout d.W d.P d.N1 d.k).lamMax d.P d.N1 d.k m) →
    ∀ t' : ℝ,
    BlendBox d.W d.L d.P d.eps d.epsS d.N1 d.k (Protocol.familyReadout d.W d.P d.N1 d.k m lam) m t'

  /-- At readout stage m, for each kick in [0, lamMax], the conditional step gives the blend
  logarithmic gain at tOne within kBlendGain εs of one at every t′. -/
  stepBgain : ∀ lam : ℝ, lam ∈ Icc 0 ((Protocol.readout d.W d.P d.N1 d.k).lamMax d.P d.N1 d.k m) →
    ∀ t' : ℝ,
    BlendGain d.W d.L d.P d.eps d.epsS d.N1 d.k
      (Protocol.familyReadout d.W d.P d.N1 d.k m lam) m t'

  /-- At readout stage m, for each kick in [0, lamMax], the conditional step gives negative top
  temperature and vorticity with the kTopPair εs vorticity bound during blend at every t′. -/
  stepBtopPair : ∀ lam : ℝ, lam ∈
    Icc 0 ((Protocol.readout d.W d.P d.N1 d.k).lamMax d.P d.N1 d.k m) → ∀ t' : ℝ,
    BlendTopPair d.W d.L d.P d.eps d.epsS d.N1 d.k
      (Protocol.familyReadout d.W d.P d.N1 d.k m lam) m t'

  /-- At stage m, every real kick and t′ satisfy the conditional steer prescription ζ_{m,0} =
  ZsteerAt and its angle and coefficient identities. -/
  stepS : ∀ lam t' : ℝ,
    SteerPrescription d.W d.L d.P d.eps d.epsS d.N1 d.k
        (Protocol.familyReadout d.W d.P d.N1 d.k m lam) m lam t'

  /-- At stage m, every kick in [0, lamMax] and every t′ satisfy the conditional old-strain
  angle, error, coefficient and drift estimates. -/
  oldStrain : ∀ lam : ℝ, lam ∈ Icc 0 ((Protocol.readout d.W d.P d.N1 d.k).lamMax d.P d.N1 d.k m) →
    ∀ t' : ℝ,
    OldStrain d.W d.L d.P d.eps d.epsS d.N1 d.k (Protocol.familyReadout d.W d.P d.N1 d.k m lam) m t'

  /-- At stage m, every real kick and t′ satisfy the conditional normalized steer equations for
  angles, length, vorticity, slope and log amplitude. -/
  steerReduction : ∀ lam t' : ℝ,
    SteerReduction d.W d.L d.P d.eps d.epsS d.N1 d.k
      (Protocol.familyReadout d.W d.P d.N1 d.k m lam) m lam t'

  /-- At stage m, every real kick and t′ satisfy the conditional comparison-model bound with
  error (1+kRed+kChi1+kW0+kV0) εs. -/
  model : ∀ lam t' : ℝ,
    SteerReductionModel d.W d.L d.P d.eps d.epsS d.N1 d.k
      (Protocol.familyReadout d.W d.P d.N1 d.k m lam) m lam t'

  /-- At stage m, every real kick and t′ satisfy the conditional negative-temperature, positive
  initial slope and normalized slope lower bounds. -/
  signs : ∀ lam t' : ℝ,
    SteerReductionSigns d.W d.L d.P d.eps d.epsS d.N1 d.k
      (Protocol.familyReadout d.W d.P d.N1 d.k m lam) m lam t'

/-- The exact growth step and the growth box step together, from `FamAt`. -/
theorem FamAt.stepGEB {d : LeafData} {m : ℕ} (f : FamAt d m) :
    ∀ lam : ℝ, lam ∈ Icc 0 ((Protocol.readout d.W d.P d.N1 d.k).lamMax d.P d.N1 d.k m) → ∀ t' : ℝ,
      GrowthExact d.W d.L d.P d.eps d.epsS d.N1 d.k
        (Protocol.familyReadout d.W d.P d.N1 d.k m lam) m t' ∧
        GrowthBox d.W d.L d.P d.eps d.epsS d.N1 d.k
          (Protocol.familyReadout d.W d.P d.N1 d.k m lam) m t' :=
  fun lam hl t' ↦ ⟨f.stepGexact lam hl t', f.stepGbox lam hl t'⟩

/-- `NoDefault` of a stage gives the weaker `NoDefaultRuns`. -/
private theorem noDefaultRuns_of_noDefault {pr : SteerProfiles} {th : StageField.Thresholds} {n : ℕ}
    {S : Protocol.StageSetup n} (h : S.NoDefault pr th) : NoDefaultRuns pr th S :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- From the step rows, `NoDefaultRuns` of stage `m - 1`, `NoDefault` and `hypH` below and `hypH` at
`m`, the instances `FamAt d m`. -/
private theorem famAt_of_runs (d : LeafData) (hst : GenStanding d) (rows : StepRows) {m : ℕ}
    (hm : 2 ≤ m) (hnd : NoDefaultRuns d.pd.pr d.pd.th (Protocol.Readout.stageSetup d.pd (m - 1)))
    (hHb : ∀ n : ℕ, 2 ≤ n → n ≤ m - 1 →
      hypH d.W d.L d.P d.eps d.epsS d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k) n)
    (hNDb : ∀ n : ℕ, n < m - 1 →
      Protocol.StageSetup.NoDefault d.pd.pr d.pd.th (Protocol.Readout.stageSetup d.pd n))
    (hH : hypH d.W d.L d.P d.eps d.epsS d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k) m) :
    FamAt d m := by
  have h_stepG := rows.stepG d.W d.L d.P d.eps d.epsS d.N1 d.k hst.hW hst.hL hst.hDom
      hst.hP hst.hPW hst.hε
    hst.hεle hst.hεs hst.hsmall hst.hML hst.hk hst.hschedF m hm hnd hHb hNDb hH
  have h_stepB := rows.stepB d.W d.L d.P d.eps d.epsS d.N1 d.k hst.hW hst.hL hst.hDom
      hst.hP hst.hPW hst.hε
    hst.hεle hst.hεs hst.hsmall hst.hML hst.hk hst.hschedF m hm hnd hHb hNDb hH
  have h_stepGexact := rows.stepGexact d.W d.L d.P d.eps d.epsS d.N1 d.k hst.hW hst.hL hst.hDom
      hst.hP hst.hPW hst.hε
    hst.hεle hst.hεs hst.hsmall hst.hML hst.hk hst.hschedF m hm hnd hHb hNDb hH
  have h_stepGbox := rows.stepGbox d.W d.L d.P d.eps d.epsS d.N1 d.k hst.hW hst.hL hst.hDom
      hst.hP hst.hPW hst.hε
    hst.hεle hst.hεs hst.hsmall hst.hML hst.hk hst.hschedF m hm hnd hHb hNDb hH
  have h_stepGhitbox := rows.stepGhitbox d.W d.L d.P d.eps d.epsS d.N1 d.k hst.hW hst.hL hst.hDom
      hst.hP hst.hPW hst.hε
    hst.hεle hst.hεs hst.hsmall hst.hML hst.hk hst.hschedF m hm hnd hHb hNDb hH
  have h_stepGreach := rows.stepGreach d.W d.L d.P d.eps d.epsS d.N1 d.k hst.hW hst.hL hst.hDom
      hst.hP hst.hPW hst.hε
    hst.hεle hst.hεs hst.hsmall hst.hML hst.hk hst.hschedF m hm hnd hHb hNDb hH
  have h_stepGtop := rows.stepGtop d.W d.L d.P d.eps d.epsS d.N1 d.k hst.hW hst.hL hst.hDom
      hst.hP hst.hPW hst.hε
    hst.hεle hst.hεs hst.hsmall hst.hML hst.hk hst.hschedF m hm hnd hHb hNDb hH
  have h_stepBbox := rows.stepBbox d.W d.L d.P d.eps d.epsS d.N1 d.k hst.hW hst.hL hst.hDom
      hst.hP hst.hPW hst.hε
    hst.hεle hst.hεs hst.hsmall hst.hML hst.hk hst.hschedF m hm hnd hHb hNDb hH
  have h_stepBgain := rows.stepBgain d.W d.L d.P d.eps d.epsS d.N1 d.k hst.hW hst.hL hst.hDom
      hst.hP hst.hPW hst.hε
    hst.hεle hst.hεs hst.hsmall hst.hML hst.hk hst.hschedF m hm hnd hHb hNDb hH
  have h_stepBtopPair := rows.stepBtopPair d.W d.L d.P d.eps d.epsS d.N1 d.k hst.hW hst.hL hst.hDom
      hst.hP hst.hPW hst.hε
    hst.hεle hst.hεs hst.hsmall hst.hML hst.hk hst.hschedF m hm hnd hHb hNDb hH
  have h_stepS := rows.stepS d.W d.L d.P d.eps d.epsS d.N1 d.k hst.hW hst.hL hst.hDom
      hst.hP hst.hPW hst.hε
    hst.hεle hst.hεs hst.hsmall hst.hML hst.hk hst.hschedF m hm hnd hHb hNDb hH
  have h_lem414 : ∀ lam t' : ℝ,
      SteerReduction d.W d.L d.P d.eps d.epsS d.N1 d.k
        (Protocol.familyReadout d.W d.P d.N1 d.k m lam) m lam t' :=
    fun lam t' ↦ rows.steerReduction d.W d.L d.P d.eps d.epsS d.N1 d.k hst.hW hst.hL hst.hDom
      hst.hP hst.hPW hst.hε
      hst.hεle hst.hεs hst.hsmall hst.hk hst.hschedF m lam t' hnd
  have h_model : ∀ lam t' : ℝ,
      SteerReductionModel d.W d.L d.P d.eps d.epsS d.N1 d.k
        (Protocol.familyReadout d.W d.P d.N1 d.k m lam) m lam t' :=
    fun lam t' ↦ rows.model d.W d.L d.P d.eps d.epsS d.N1 d.k hst.hW hst.hL hst.hDom
      hst.hP hst.hPW hst.hε
      hst.hεle hst.hεs hst.hsmall hst.hk hst.hschedF m lam t' hnd
  have h_signs : ∀ lam t' : ℝ,
      SteerReductionSigns d.W d.L d.P d.eps d.epsS d.N1 d.k
        (Protocol.familyReadout d.W d.P d.N1 d.k m lam) m lam t' :=
    fun lam t' ↦ rows.signs d.W d.L d.P d.eps d.epsS d.N1 d.k hst.hW hst.hL hst.hDom
      hst.hP hst.hPW hst.hε
      hst.hεle hst.hεs hst.hsmall hst.hk hst.hschedF m lam t' hnd
  have h13 : ∀ lam : ℝ, lam ∈ Icc 0 ((Protocol.readout d.W d.P d.N1 d.k).lamMax d.P d.N1 d.k m) →
      ∀ t' : ℝ,
      OldStrain d.W d.L d.P d.eps d.epsS d.N1 d.k
        (Protocol.familyReadout d.W d.P d.N1 d.k m lam) m t' :=
    fun lam hl t' ↦
      ⟨rows.oldStrain_a d.W d.L d.P d.eps d.epsS d.N1 d.k hst.hW hst.hL hst.hDom
        hst.hP hst.hPW hst.hε
    hst.hεle hst.hεs hst.hsmall hst.hk hst.hschedF m hnd lam hl t',
        rows.oldStrain_b d.W d.L d.P d.eps d.epsS d.N1 d.k hst.hW hst.hL hst.hDom
          hst.hP hst.hPW hst.hε
    hst.hεle hst.hεs hst.hsmall hst.hk hst.hschedF m hnd lam hl t',
        rows.oldStrain_c d.W d.L d.P d.eps d.epsS d.N1 d.k hst.hW hst.hL hst.hDom
          hst.hP hst.hPW hst.hε
    hst.hεle hst.hεs hst.hsmall hst.hk hst.hschedF m hnd lam hl t',
        rows.oldStrain_d d.W d.L d.P d.eps d.epsS d.N1 d.k hst.hW hst.hL hst.hDom
          hst.hP hst.hPW hst.hε
    hst.hεle hst.hεs hst.hsmall hst.hk hst.hschedF m hnd lam hl t'⟩
  exact ⟨h_stepG, h_stepB, h_stepGexact, h_stepGbox, h_stepGhitbox, h_stepGreach, h_stepGtop,
      h_stepBbox, h_stepBgain, h_stepBtopPair, h_stepS, h13, h_lem414, h_model, h_signs⟩

/-- `famAt_of_runs` with `NoDefault` in place of `NoDefaultRuns`. -/
private theorem famAt_of (d : LeafData) (hst : GenStanding d) (rows : StepRows) {m : ℕ} (hm : 2 ≤ m)
    (hnd : Protocol.StageSetup.NoDefault d.pd.pr d.pd.th (Protocol.Readout.stageSetup d.pd (m - 1)))
    (hHb : ∀ n : ℕ, 2 ≤ n → n ≤ m - 1 →
      hypH d.W d.L d.P d.eps d.epsS d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k) n)
    (hNDb : ∀ n : ℕ, n < m - 1 →
      Protocol.StageSetup.NoDefault d.pd.pr d.pd.th (Protocol.Readout.stageSetup d.pd n))
    (hH : hypH d.W d.L d.P d.eps d.epsS d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k) m) :
    FamAt d m :=
  famAt_of_runs d hst rows hm (noDefaultRuns_of_noDefault hnd) hHb hNDb hH

/-- `FamAt` at the top stage `j + 1`, for leaf data in standing with the stage conclusions. -/
theorem famAt_top (d : LeafData) (hst : GenStanding d) {R : LeafData → StageBoxLists}
    (hC : Protocol.StageSetup.StageConclusions d.pd.pr d.pd.th
      (Protocol.Readout.stageSetup d.pd d.j)
      ((R d).runData d.pd d.j)) (rows : StepRows) : FamAt d (d.j + 1) :=
  famAt_of d hst rows (by have := hst.one_le; omega) (noDefault_top d hC)
    (fun n h2 hn ↦ hst.hHbelow n h2 (by omega)) (fun n hn ↦ hst.noDefaultBelow n (by omega))
      (hypH_top d hst)

/-- `FamAt` together with the closure statement at stage `m`. -/
structure LowerAt (d : LeafData) (m : ℕ) : Prop extends FamAt d m where

  /-- Every kick in [0, lamMax] satisfies the full bootstrap to tB, recovered blend bands and
  recovered steer length, angle, gain and vorticity bands. -/
  clos : Closure d.W d.L d.P d.eps d.epsS d.N1 d.k m

/-- `LowerAt d m` from the step rows, the closed closure statement and the facts of `famAt_of`. -/
private theorem lowerAt_of (d : LeafData) (hst : GenStanding d) (rows : StepRows)
    (hclos : ClosureClosed) {m : ℕ}
    (hm : 2 ≤ m)
    (hnd : Protocol.StageSetup.NoDefault d.pd.pr d.pd.th (Protocol.Readout.stageSetup d.pd (m - 1)))
    (hHb : ∀ n : ℕ, 2 ≤ n → n ≤ m - 1 →
      hypH d.W d.L d.P d.eps d.epsS d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k) n)
    (hNDb : ∀ n : ℕ, n < m - 1 →
      Protocol.StageSetup.NoDefault d.pd.pr d.pd.th (Protocol.Readout.stageSetup d.pd n))
    (hH : hypH d.W d.L d.P d.eps d.epsS d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k) m) :
    LowerAt d m := by
  have f := famAt_of d hst rows hm hnd hHb hNDb hH
  have hcl := hclos d.W d.L d.P d.eps d.epsS d.N1 d.k hst.hW hst.hL hst.hDom hst.hP hst.hPW hst.hε
    hst.hεle hst.hεs hst.hsmall hst.hML hst.hk hst.hschedF m hm hnd hHb hNDb hH f.stepGEB
      f.stepGhitbox f.stepBbox
    f.stepS f.oldStrain f.steerReduction f.model f.signs f.stepBgain
  exact ⟨f, hcl⟩

/-- `LowerAt` at the top stage `j + 1`, for leaf data in standing with the stage conclusions. -/
theorem lowerAt_top (d : LeafData) (hst : GenStanding d) {R : LeafData → StageBoxLists}
    (hC : Protocol.StageSetup.StageConclusions d.pd.pr d.pd.th
      (Protocol.Readout.stageSetup d.pd d.j)
      ((R d).runData d.pd d.j)) (rows : StepRows) (hclos : ClosureClosed) :
    LowerAt d (d.j + 1) :=
  lowerAt_of d hst rows hclos (by have := hst.one_le; omega)
    (by rw [Nat.add_sub_cancel]; exact hC.noDefault)
    (fun n h2 hn ↦ hst.hHbelow n h2 (by omega)) (fun n hn ↦ hst.noDefaultBelow n (by omega))
      (hypH_top d hst)

/-- `LowerAt` at every stage `2 ≤ m ≤ j`, for leaf data in standing. -/
theorem lowerAt_below (d : LeafData) (hst : GenStanding d) (rows : StepRows)
    (hclos : ClosureClosed) {m : ℕ}
    (hm : 2 ≤ m) (hmj : m ≤ d.j) : LowerAt d m :=
  lowerAt_of d hst rows hclos hm (hst.noDefaultBelow (m - 1) (by omega))
    (fun n h2 hn ↦ hst.hHbelow n h2 (by omega)) (fun n hn ↦ hst.noDefaultBelow n (by omega))
      (hst.hHbelow m hm hmj)

end CloseInstances
end StageAux
end Skeleton
end AffineCore
