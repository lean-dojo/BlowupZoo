/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.ReducedSystem.Dressed.Parking
import BoussinesqBlowup.Original.TowerEstimates.TheoremR.OrrStrain.TorqueFeed

public import BoussinesqBlowup.Original.Tower.TheoremK.Prefixes

/-!
# Theorem K: the infinite tower

`towerSpec_of_glue` transports every record of the prefixes to the glued tower: stage runs
(`isStageRun_transport`), the partial differential equation, size and jet records
(`stagePDE_transport`, `stageSizes_transport`, `siteJetBounds_transport`), the stage conditions,
the drive records and the slot box. `towerExists` builds the prefixes, glues them and transports
the records, and returns a tower satisfying `TowerSpec`. Chapter 09 describes the steps. The
specification, the prefixes and the gluing are in `BoussinesqBlowup.Tower.TheoremK.Prefixes`.

## How it works

Theorem H extends a finite tower by one landed stage, so we build the infinite tower as a limit
of prefixes. `tower_prefixes` applies Theorem H once per stage, with `β` chosen by the halving
rule, and gets a sequence of towers whose `n`-th member has layers `1` to `n` parked and agrees
with the next member up to `t n`. `tower_glue` takes as each field of the glued tower `T` the
eventual value of that field along the sequence, and `T` agrees with every prefix. `glue_pins`
reads off the quantities that this agreement fixes up to `t K`, and the transport lemmas carry
each record of a prefix over to `T`; together they give `towerSpec_of_glue`.

## The step: the tower

The eighth step of the construction builds the infinite tower: the base stage, in which layer 1
grows on the base plane wave and parks, and then every later stage by Theorem H, glued into one
tower that satisfies its specification.

### Main results of the step

* `BoussinesqBlowup.Tower.base_exists`: the base stage exists. Under the undressed windows and
  potential theory, for gauges above a constant and with the analytic rows, there is a tower with
  its base conditions, the state at stage `1`, layer 1 landed, `N 1 ≥ 139 sqrt (κ A0)`,
  `rho 1 ≥ 2.8e23`, the escalation condition and the duration bound.
* `BoussinesqBlowup.Tower.towerExists`: Theorem K. Given the analytic rows, the thresholds, the
  windows and the base stage, there is a tower satisfying `BoussinesqBlowup.Tower.TowerSpec`.
* `BoussinesqBlowup.Tower.TowerSpec`: the specification of a finished tower, with the bounds on
  `κ`, the base conditions, the state at every stage, every stage a landed run with its hump length
  in `[1.47, 1.60]`, the gain, length and threshold bounds, the escalation condition, the halving
  rule, and the windows and records on every stage.
* `BoussinesqBlowup.Tower.tower_prefixes`: a sequence of towers, the `n`-th with layers `1` to `n`
  parked, each agreeing with the next up to `t n`.

### How the step works

The base stage repeats the argument of Theorem H for the first layer
(`BoussinesqBlowup.Tower.base_family`, `BoussinesqBlowup.Tower.base_select`): a family of base runs,
one for every hump length, with a continuous landing function, and the first zero of the landing
function, found from the crossing and the parking of the undressed over-tilt trajectory. Theorem H
applied once per stage gives the prefixes, each agreeing with the next up to its last parking
time, and `BoussinesqBlowup.Tower.towerSpec_of_glue` transports every record of the prefixes to
the tower whose fields are the eventual values of the sequence.

### Place in the proof

The step uses the tower data (`BoussinesqBlowup/TowerData/`), the tower estimates
(`BoussinesqBlowup/TowerEstimates/`) and the stage step (`BoussinesqBlowup/StageStep/`), and its
base stage imports `BoussinesqBlowup.Num.PreCrossing`. The solution reads a tower satisfying
`TowerSpec`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace BoussinesqBlowup
namespace Tower
open Layer

/-- Two towers that agree up to stage `K` have the same stirrer, wave vectors, amplitudes, gradient
sizes, angles, clocks and rates for every layer and time up to `t K`. -/
theorem glue_pins {κ : ℝ} {Pr : Profiles} (S T : TowerData κ Pr) (K : ℕ)
    (h : S.AgreesUpTo T K) (hmono : StrictMonoOn S.t {i | i ≤ K}) (h0 : 0 ≤ S.t 0) :
    (∀ t', t' ≤ S.t K → T.ψ t' = S.ψ t' ∧ deriv T.ψ t' = deriv S.ψ t') ∧
    (∀ m, m ≤ K → ∀ t', t' ≤ S.t K →
      T.xiN m t' = S.xiN m t' ∧ T.xi m t' = S.xi m t' ∧ T.growth m t' = S.growth m t' ∧
      T.whatD m t' = S.whatD m t' ∧ T.Theta m t' = S.Theta m t' ∧ T.Omega m t' = S.Omega m t' ∧
      T.Agrad m t' = S.Agrad m t' ∧ T.zc m t' = S.zc m t' ∧ T.tauTilt m t' = S.tauTilt m t') ∧
    (∀ m, m + 1 ≤ K → T.sigmaS2 m = S.sigmaS2 m ∧
      ∀ t', t' ≤ S.t K → T.clock m t' = S.clock m t' ∧ T.delta m t' = S.delta m t') ∧
    (∀ m, m ≤ K + 1 → S.tIn m ≤ S.t K → ∀ τ', τ' ≤ S.t K → T.bg m τ' = S.bg m τ') ∧
    (∀ m, m ≤ K → ∀ t', t' ≤ S.t K → T.Strue m t' = S.Strue m t') ∧
    (∀ k, k + 1 ≤ K → (∀ t', t' ≤ S.t K → T.childC k t' = S.childC k t') ∧
      (S.manStart (k + 1) ≤ S.t K → T.varpiS k = S.varpiS k ∧ (∀ s, T.ofSlow k s = S.ofSlow k s) ∧
        ∀ t', T.slow k t' = S.slow k t')) := by
  have htle : ∀ i, i ≤ K → S.t i ≤ S.t K := fun i hi ↦
    hmono.monotoneOn (by simpa using hi) (by simp) hi
  obtain ⟨hsc, -, -, hb⟩ := BoussinesqBlowup.TowerEstimates.TowerData.agrees_scalars S T K h hmono
  have hψ : ∀ t', t' ≤ S.t K → T.ψ t' = S.ψ t' := h.control
  have hder : ∀ t', t' ≤ S.t K → deriv T.ψ t' = deriv S.ψ t' := by
    intro s hs
    rcases eq_or_lt_of_le hs with h' | h'
    · rw [h']; exact h.control_deriv
    · apply Filter.EventuallyEq.deriv_eq
      filter_upwards [Iio_mem_nhds h'] with u hu
      exact h.control u (le_of_lt hu)
  have hP : ∀ m, m ≤ K → T.P m = S.P m := fun m hm ↦ (h.params m hm).1
  have hN : ∀ m, m ≤ K → T.N m = S.N m := fun m hm ↦ (hsc m hm).2.2.2.1
  have ht : ∀ m, m ≤ K → T.t m = S.t m := fun m hm ↦ (h.times m hm).1
  have hms : ∀ m, m ≤ K → T.manStart m = S.manStart m := fun m hm ↦ (h.times m hm).2
  have hpsi0 : ∀ m, m ≤ K → T.psi0 m = S.psi0 m := fun m hm ↦ (hsc m hm).2.2.2.2.2.2.2.2
  have htIn : ∀ m, m ≤ K + 1 → T.tIn m = S.tIn m := fun m hm ↦ by
    unfold TowerData.tIn; exact ht (m - 1) (by omega)
  have htInle : ∀ m, m ≤ K → S.tIn m ≤ S.t K := fun m hm ↦ by
    unfold TowerData.tIn; exact htle (m - 1) (by omega)
  have hxiN : ∀ m, m ≤ K → ∀ t', t' ≤ S.t K → T.xiN m t' = S.xiN m t' := by
    intro m hm t' ht'
    unfold TowerData.xiN
    by_cases hm0 : m = 0
    · simp only [hm0, ite_true]; rw [hψ t' ht']
    · simp only [hm0, ite_false]; rw [(h.fields m hm t' ht').2.2.2]
  have hxi : ∀ m, m ≤ K → ∀ t', t' ≤ S.t K → T.xi m t' = S.xi m t' := by
    intro m hm t' ht'; unfold TowerData.xi; rw [hN m hm, hxiN m hm t' ht']
  have hR0 : ∀ m, m ≤ K → ∀ t', t' ≤ S.t K → T.Rhat m t' (T.tIn m) = S.Rhat m t' (S.tIn m) := by
    intro m hm t' ht'
    rw [htIn m (by omega)]
    exact (h.kin m hm (S.tIn m) (htInle m hm) t' ht').2
  have hgrowth : ∀ m, m ≤ K → ∀ t', t' ≤ S.t K → T.growth m t' = S.growth m t' := by
    intro m hm t' ht'; unfold TowerData.growth; rw [hR0 m hm t' ht']
  have hwhatD : ∀ m, m ≤ K → ∀ t', t' ≤ S.t K → T.whatD m t' = S.whatD m t' := by
    intro m hm t' ht'; unfold TowerData.whatD; rw [hR0 m hm t' ht']
  have hramp : ∀ m, m ≤ K → ∀ t', T.ramp m t' = S.ramp m t' := by
    intro m hm t'; unfold TowerData.ramp; rw [hN (m - 1) (by omega), htIn m (by omega)]
  have hTheta : ∀ m, m ≤ K → ∀ t', t' ≤ S.t K → T.Theta m t' = S.Theta m t' := by
    intro m hm t' ht'; unfold TowerData.Theta
    rw [hb, hP m hm, hramp m hm t', hgrowth m hm t' ht']
  have hbg : ∀ m, m ≤ K + 1 → S.tIn m ≤ S.t K → ∀ τ', τ' ≤ S.t K → T.bg m τ' = S.bg m τ' :=
    fun m hm hin τ' hτ ↦ bg_eq_of_agrees S T K h m hm hin τ' hτ
  have hOm0 : ∀ t', t' ≤ S.t K → T.Om0 t' = S.Om0 t' := by
    intro t' ht'
    unfold TowerData.Om0
    rw [hb]
    congr 1
    apply intervalIntegral.integral_congr
    intro τ hτ
    change Real.sin (T.ψ τ) = Real.sin (S.ψ τ)
    rw [hψ τ ?_]
    rcases le_total 0 t' with h0t | h0t
    · rw [uIcc_of_le h0t] at hτ; exact hτ.2.trans ht'
    · rw [uIcc_of_ge h0t] at hτ; exact hτ.2.trans (h0.trans (htle 0 (Nat.zero_le _)))
  have hOmega : ∀ m, m ≤ K → ∀ t', t' ≤ S.t K → T.Omega m t' = S.Omega m t' := by
    intro m hm t' ht'; unfold TowerData.Omega
    by_cases hm0 : m = 0
    · simp only [hm0, ite_true]; exact hOm0 t' ht'
    · simp only [hm0, ite_false]
      unfold TowerData.nu TowerData.Aflat4 TowerData.Glt
      rw [hN m hm, htIn m (by omega), hbg m (by omega) (htInle m hm) _ (htInle m hm),
          hramp m hm t', hP m hm,
        hwhatD m hm t' ht']
  have hAgrad : ∀ m, m ≤ K → ∀ t', t' ≤ S.t K → T.Agrad m t' = S.Agrad m t' := by
    intro m hm t' ht'; unfold TowerData.Agrad; rw [hTheta m hm t' ht', hxi m hm t' ht']
  have hzc : ∀ m, m ≤ K → ∀ t', t' ≤ S.t K → T.zc m t' = S.zc m t' := by
    intro m hm t' ht'; unfold TowerData.zc; rw [hxiN m hm t' ht']
  have htau : ∀ m, m ≤ K → ∀ t', t' ≤ S.t K → T.tauTilt m t' = S.tauTilt m t' := by
    intro m hm t' ht'; unfold TowerData.tauTilt; rw [hzc m hm t' ht']
  have hS2 : ∀ m, m + 1 ≤ K → T.sigmaS2 m = S.sigmaS2 m := by
    intro m hm
    unfold TowerData.sigmaS2
    rw [ht (m + 1) hm, hAgrad m (by omega) _ (htle (m + 1) hm)]
  have hStrue : ∀ m, m ≤ K → ∀ t', t' ≤ S.t K → T.Strue m t' = S.Strue m t' := by
    intro m hm t' ht'; unfold TowerData.Strue TowerData.Dlt
    rw [hxiN m hm t' ht', hder t' ht', hbg m (by omega) (htInle m hm) t' ht']
  refine ⟨fun t' ht' ↦ ⟨hψ t' ht', hder t' ht'⟩, fun m hm t' ht' ↦
      ⟨hxiN m hm t' ht', hxi m hm t' ht',
    hgrowth m hm t' ht', hwhatD m hm t' ht', hTheta m hm t' ht', hOmega m hm t' ht',
      hAgrad m hm t' ht',
    hzc m hm t' ht', htau m hm t' ht'⟩, fun m hm ↦ ⟨hS2 m hm, fun t' ht' ↦ ⟨?_, ?_⟩⟩, hbg, hStrue,
    fun k hk ↦ ⟨fun t' ht' ↦ ?_, fun hle ↦ ?_⟩⟩
  · unfold TowerData.clock; rw [hOmega m (by omega) t' ht', hS2 m hm]
  · unfold TowerData.delta; rw [hzc m (by omega) t' ht', hzc (m + 1) hm t' ht']
  · unfold TowerData.childC; rw [hpsi0 (k + 1) hk, hxiN (k + 1) hk t' ht', hxiN k (by omega) t' ht']
  · have hv : T.varpiS k = S.varpiS k := by
      unfold TowerData.varpiS; rw [hpsi0 (k + 1) hk, hms (k + 1) hk, hAgrad k (by omega) _ hle]
    refine ⟨hv, fun s ↦ ?_, fun t' ↦ ?_⟩
    · unfold TowerData.ofSlow; rw [hms (k + 1) hk, hv]
    · unfold TowerData.slow; rw [hpsi0 (k + 1) hk, hms (k + 1) hk, hAgrad k (by omega) _ hle]

/-- A recipe can be recast along equalities of degree and background without changing its phase,
propagators or layers. -/
private theorem isStageRun_transport_aux_cast {κ : ℝ} {M M' : ℕ} {B B' : Background}
    (hM : M = M') (hB : B = B')
    (R' : RecipeKin κ M' B') :
    ∃ R : RecipeKin κ M B, R.X = R'.X ∧ R.Phi = R'.Phi ∧ R.Rhat = R'.Rhat ∧
      ∀ (Pr : Profiles) (p : LayerParams) (Np : ℝ), Layer.thetaLayer Pr p R Np =
        Layer.thetaLayer Pr p R' Np ∧
        Layer.omegaLayer Pr p R Np = Layer.omegaLayer Pr p R' Np ∧ Layer.uLayer Pr p R Np =
          Layer.uLayer Pr p R' Np := by
  subst hM; subst hB
  exact ⟨R', rfl, rfl, rfl, fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩⟩

/-- A stage run of a prefix is a stage run of every tower that agrees with it one stage further. -/
private theorem isStageRun_transport {κ : ℝ} {Pr : Profiles} (S T : TowerData κ Pr) (k : ℕ)
    (h : S.AgreesUpTo T (k + 1)) (hmono : StrictMonoOn S.t {i | i ≤ k + 1}) (h0 : 0 ≤ S.t 0)
    (c : ControlMember flatScheme) (β : ℝ) (hrun : S.IsStageRun flatScheme S k c β)
    (hdiff : DifferentiableAt ℝ T.ψ (S.t (k + 1))) :
    T.IsStageRun flatScheme T k c β := by
  obtain ⟨hψd, hpt, -, hbg, hSt, hch⟩ := glue_pins S T (k + 1) h hmono h0
  obtain ⟨hsc, hss, -, _⟩ :=
    BoussinesqBlowup.TowerEstimates.TowerData.agrees_scalars S T (k + 1) h hmono
  have htle : ∀ i, i ≤ k + 1 → S.t i ≤ S.t (k + 1) := fun i hi ↦
    hmono.monotoneOn (by simpa using hi) (by simp) hi
  have ht : ∀ i, i ≤ k + 1 → T.t i = S.t i := fun i hi ↦ (h.times i hi).1
  have hms : T.manStart (k + 1) = S.manStart (k + 1) := (h.times (k + 1) le_rfl).2
  have hP : ∀ i, i ≤ k + 1 → T.P i = S.P i := fun i hi ↦ (h.params i hi).1
  have hN : ∀ i, i ≤ k + 1 → T.N i = S.N i := fun i hi ↦ (hsc i hi).2.2.2.1
  have htIn : ∀ m, m ≤ k + 2 → T.tIn m = S.tIn m := fun m hm ↦ by
    unfold TowerData.tIn; exact ht (m - 1) (by omega)
  have htInle : ∀ m, m ≤ k + 2 → S.tIn m ≤ S.t (k + 1) := fun m hm ↦ by
    unfold TowerData.tIn; exact htle (m - 1) (by omega)
  have hψ0 : T.psi0 (k + 1) = S.psi0 (k + 1) := (hsc (k + 1) le_rfl).2.2.2.2.2.2.2.2
  have hmsS : S.manStart (k + 1) < S.t (k + 1) := hrun.tD_gt.2
  have hmsle : S.manStart (k + 1) ≤ S.t (k + 1) := hmsS.le
  have htk : S.t k ≤ S.t (k + 1) := htle k (by omega)
  obtain ⟨hchC, hslow⟩ := hch k le_rfl
  obtain ⟨_, hofSlow, hslow'⟩ := hslow hmsle
  have hψ : ∀ t', t' ≤ S.t (k + 1) → T.ψ t' = S.ψ t' := fun t' ht' ↦ (hψd t' ht').1
  have hPhi : ∀ m, m ≤ k + 1 → ∀ s, s ≤ S.t (k + 1) → ∀ t', t' ≤ S.t (k + 1) →
      T.Phi m t' s = S.Phi m t' s :=
    fun m hm s hs t' ht' ↦ (h.kin m hm s hs t' ht').1
  have hRhat : ∀ m, m ≤ k + 1 → ∀ s, s ≤ S.t (k + 1) → ∀ t', t' ≤ S.t (k + 1) →
      T.Rhat m t' s = S.Rhat m t' s :=
    fun m hm s hs t' ht' ↦ (h.kin m hm s hs t' ht').2
  refine
    { agrees := ⟨rfl, fun _ _ ↦ ⟨rfl, fun _ ↦ rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ rfl, rfl,
        fun _ _ _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩, fun _ _ _ _ _ _ ↦ ⟨rfl, rfl⟩⟩
      tD_gt := by rw [ht k (by omega), hms, ht (k + 1) le_rfl]; exact hrun.tD_gt
      beta := by rw [hP (k + 1) le_rfl]; exact hrun.beta
      dsel := by rw [(h.params k (by omega)).2 (by omega)]; exact hrun.dsel
      sched := ?_
      lam := ?_
      window_law := ?_
      win_pos := by rw [ht k (by omega), hms]; exact hrun.win_pos
      slope_in := ?_
      slope_first := ?_
      slope_out := ?_
      manoeuvre := ?_
      smooth := ?_
      smooth_ends := ?_
      kin_cont := ?_
      kin := ?_
      realised := ?_ }
  · have hfa : T.frakAman k = S.frakAman k := by
      unfold TowerData.frakAman
      rw [hms, (hpt k (by omega) _ hmsle).2.2.2.2.2.2.1]
    rw [hP (k + 1) le_rfl, (hss (k + 1) (by omega)).1, hfa]
    exact hrun.sched
  · rw [hP (k + 1) le_rfl, ht (k + 1) le_rfl, (hpt (k + 1) le_rfl _ le_rfl).2.2.1]
    exact hrun.lam
  · rw [ht k (by omega), hms]
    intro t' ht'
    have ht'le : t' ≤ S.t (k + 1) := ht'.2.trans hmsle
    rw [hSt k (by omega) t' ht'le]
    exact (hrun.window_law t' ht').congr (fun u hu ↦ hψ u (hu.2.trans hmsle)) (hψ t' ht'le)
  · rw [ht k (by omega), hchC _ htk, hψ0]
    exact hrun.slope_in
  · intro hk t' ht'
    rw [ht k (by omega), hms] at ht'
    rw [hchC t' (ht'.2.le.trans hmsle), hψ0]
    exact hrun.slope_first hk t' ht'
  · rw [hms, hchC _ hmsle, hψ0]
    exact hrun.slope_out
  · obtain ⟨ψref, href0, hrefd, hexc⟩ := hrun.manoeuvre
    obtain ⟨sv, σv, hsv, h1, h2, h3, h4, h5⟩ := hexc
    have hSD : S.slow k (S.t (k + 1)) = S.varpiS k * (S.t (k + 1) - S.manStart (k + 1)) := by rfl
    have hϖ : 0 < S.varpiS k := by
      have hpos : 0 < S.slow k (S.t (k + 1)) := by rw [h5]; linarith [c.pos]
      rw [hSD] at hpos
      exact pos_of_mul_pos_left hpos (by linarith)
    have hof_le : ∀ s, s ≤ S.slow k (S.t (k + 1)) → S.ofSlow k s ≤ S.t (k + 1) := by
      intro s hs
      unfold TowerData.ofSlow
      rw [hSD] at hs
      have : s / S.varpiS k ≤ S.t (k + 1) - S.manStart (k + 1) := by
        rw [div_le_iff₀ hϖ]; linarith
      linarith
    have hslow_of : ∀ s, S.slow k (S.ofSlow k s) = s := by
      intro s
      have e : S.slow k (S.ofSlow k s) = S.varpiS k * (S.ofSlow k s - S.manStart (k + 1)) := by rfl
      rw [e]
      unfold TowerData.ofSlow
      have hne := hϖ.ne'
      field_simp
      ring
    have hC : ∀ s, s ≤ S.slow k (S.t (k + 1)) → T.childC k (T.ofSlow k s) =
        S.childC k (S.ofSlow k s) := by
      grind
    have hSDv : sv ≤ S.slow k (S.t (k + 1)) := by rw [h5]; linarith [c.pos]
    have hfrc : ∀ s, s ≤ S.slow k (S.t (k + 1)) →
        ReducedSystem.flatRealizedControl (S.psi0 (k + 1)) σv c.D sv (fun s ↦
          T.childC k (T.ofSlow k s)) s =
          ReducedSystem.flatRealizedControl (S.psi0 (k + 1)) σv c.D sv (fun s ↦
            S.childC k (S.ofSlow k s)) s := by
      intro s hs; simp only [ReducedSystem.flatRealizedControl, hC s hs]
    refine ⟨fun t' ↦ if t' ≤ S.t (k + 1) then ψref t' else
      T.ψ t' - S.psi0 (k + 1) * ReducedSystem.flatRealizedControl (S.psi0 (k + 1)) σv c.D sv
        (fun s ↦ T.childC k (T.ofSlow k s)) (S.slow k t'), ?_, ?_, ?_⟩
    · rw [hms]; simp only [ite_eq_left hmsle]; rw [hψ _ hmsle]; exact href0
    · rw [hms, ht (k + 1) le_rfl]
      intro t' ht'
      rw [hSt k (by omega) t' ht'.2]
      refine (hrefd t' ht').congr (fun u hu ↦ ?_) ?_
      · simp only [ite_eq_left hu.2]
      · simp only [ite_eq_left ht'.2]
    · rw [hψ0, ht (k + 1) le_rfl, hslow']
      refine ⟨sv, σv, hsv, fun s hs ↦ ?_, ?_, ?_, fun s hs ↦ ?_, h5⟩
      · beta_reduce; rw [hC s (hs.2.le.trans hSDv)]; exact h1 s hs
      · beta_reduce; rw [hC sv hSDv]; exact h2
      · refine h3.congr (fun s hs ↦ ?_) ?_
        · change overTilt _ _ (T.childC k (T.ofSlow k s)) = _; rw [hC s (le_trans hs hSDv)]
        · change overTilt _ _ (T.childC k (T.ofSlow k sv)) = _; rw [hC sv hSDv]
      · change T.ψ (T.ofSlow k s) - (if T.ofSlow k s ≤ S.t (k + 1) then ψref (T.ofSlow k s) else
            T.ψ (T.ofSlow k s) - S.psi0 (k + 1) * ReducedSystem.flatRealizedControl
                (S.psi0 (k + 1)) σv c.D sv
              (fun s ↦ T.childC k (T.ofSlow k s)) (S.slow k (T.ofSlow k s))) = _
        by_cases hsl : s ≤ S.slow k (S.t (k + 1))
        · rw [ite_eq_left (by rw [hofSlow]; exact hof_le s hsl), hofSlow,
              hψ _ (hof_le s hsl), hfrc s hsl]
          exact h4 s hs
        · have hgt : ¬ T.ofSlow k s ≤ S.t (k + 1) := by
            intro hle
            apply hsl
            rw [hofSlow] at hle
            unfold TowerData.ofSlow at hle
            rw [hSD]
            have h' : s / S.varpiS k ≤ S.t (k + 1) - S.manStart (k + 1) := by linarith
            rw [div_le_iff₀ hϖ] at h'
            linarith
          rw [ite_eq_right hgt, hofSlow, hslow_of]
          ring
  · rw [ht (k + 1) le_rfl]
    exact hrun.smooth.congr (fun u hu ↦ hψ u hu.2)
  · refine ⟨?_, by rw [ht (k + 1) le_rfl]; exact hdiff, ?_⟩
    · rw [ht k (by omega)]
      refine hrun.smooth_ends.1.congr_of_eventuallyEq ?_
      have hlt : S.t k < S.t (k + 1) := hrun.tD_gt.1.trans hmsS
      filter_upwards [Iio_mem_nhds hlt] with u hu
      exact hψ u (le_of_lt hu)
    · rw [ht k (by omega), (hψd _ htk).2, hSt k (by omega) _ htk]
      exact hrun.smooth_ends.2.2
  · intro m hm1 hm2
    obtain ⟨hc1, hc2, hc3⟩ := hrun.kin_cont m hm1 hm2
    rw [htIn m (by omega), ht (k + 1) le_rfl]
    have hinle := htInle m (by omega)
    refine ⟨hc1.congr (fun p hp ↦ ?_), hc2.congr (fun p hp ↦ ?_), fun s hs t' ht' ↦ ?_⟩
    · obtain ⟨hp1, hp2⟩ := Set.mem_prod.1 hp
      exact hPhi m hm2 _ hp2.2 _ hp1.2
    · obtain ⟨hp1, hp2⟩ := Set.mem_prod.1 hp
      exact hRhat m hm2 _ hp2.2 _ hp1.2
    · obtain ⟨u1, u2, u3, u4⟩ := hc3 s hs t' ht'
      rw [hPhi m hm2 _ hinle _ hs.2, hPhi m hm2 _ hs.2 _ ht'.2, hPhi m hm2 _ hinle _ ht'.2,
        hRhat m hm2 _ hinle _ hs.2, hRhat m hm2 _ hs.2 _ ht'.2, hRhat m hm2 _ hinle _ ht'.2]
      exact ⟨u1, u2, u3, u4⟩
  · intro m hm1 hm2
    obtain ⟨R', hR'⟩ := hrun.kin m hm1 hm2
    have hMeq : (T.P m).M = (S.P m).M := by rw [hP m hm2]
    have hBeq : T.bg m (T.t (k + 1)) = S.bg m (S.t (k + 1)) := by grind
    obtain ⟨R, hRX, hRΦ, hRR, -⟩ := isStageRun_transport_aux_cast hMeq hBeq R'
    refine ⟨R, ⟨fun t' ht' x ↦ ?_, fun s hs t' ht' ↦ ?_, fun s hs t' ht' ↦ ?_⟩⟩
    · rw [htIn m (by omega), ht (k + 1) le_rfl] at ht'
      rw [hRX, hR'.X_eq t' ht' x, (h.fields m hm2 t' ht'.2).2.2.2]
    · rw [htIn m (by omega), ht (k + 1) le_rfl] at hs ht'
      rw [hRΦ, hR'.Phi_eq s hs t' ht', hPhi m hm2 s hs.2 t' ht'.2]
    · rw [htIn m (by omega), ht (k + 1) le_rfl] at hs ht'
      rw [hRR, hR'.Rhat_eq s hs t' ht', hRhat m hm2 s hs.2 t' ht'.2]
  · intro m hm1 hm2 R hR t' ht' x
    have hMeq : (S.P m).M = (T.P m).M := by rw [hP m hm2]
    have hBeq : S.bg m (S.t (k + 1)) = T.bg m (T.t (k + 1)) := by grind
    obtain ⟨R', hRX, hRΦ, hRR, hlay⟩ := isStageRun_transport_aux_cast hMeq hBeq R
    rw [htIn m (by omega), ht (k + 1) le_rfl] at ht'
    have hR' : S.IsKinOn m (S.t (k + 1)) R' := by
      refine ⟨fun u hu y ↦ ?_, fun s hs u hu ↦ ?_, fun s hs u hu ↦ ?_⟩
      · have := hR.X_eq u (by rw [htIn m (by omega), ht (k + 1) le_rfl]; exact hu) y
        rw [hRX, this, (h.fields m hm2 u hu.2).2.2.2]
      · have := hR.Phi_eq s (by rw [htIn m (by omega), ht (k + 1) le_rfl]; exact hs) u
          (by rw [htIn m (by omega), ht (k + 1) le_rfl]; exact hu)
        rw [hRΦ, this, hPhi m hm2 s hs.2 u hu.2]
      · have := hR.Rhat_eq s (by rw [htIn m (by omega), ht (k + 1) le_rfl]; exact hs) u
          (by rw [htIn m (by omega), ht (k + 1) le_rfl]; exact hu)
        rw [hRR, this, hRhat m hm2 s hs.2 u hu.2]
    obtain ⟨e1, e2, e3⟩ := hrun.realised m hm1 hm2 R' hR' t' ht' x
    obtain ⟨l1, l2, l3⟩ := hlay Pr (S.P m) (S.N (m - 1))
    have hf := h.fields m hm2 t' ht'.2
    have g1 : T.θL m t' x = Layer.thetaLayer Pr (S.P m) R (S.N (m - 1)) t' x := by cas
    have g2 : T.omL m t' x = Layer.omegaLayer Pr (S.P m) R (S.N (m - 1)) t' x := by cas
    have g3 : T.uL m t' x = Layer.uLayer Pr (S.P m) R (S.N (m - 1)) t' x := by cas
    have hPm : T.P m = S.P m := hP m hm2
    have hNm : T.N (m - 1) = S.N (m - 1) := hN (m - 1) (by omega)
    simp only [hPm, hNm]
    exact ⟨g1, g2, g3⟩

/-- Recasting a recipe along equalities of degree and background preserves the amplitude bound, the
stage hypotheses, the forces and the stage output. -/
private theorem stagePDE_transport_aux_cast {κ : ℝ} {M M' : ℕ} {B B' : Background}
    (hM : M = M') (hB : B = B')
    (R' : RecipeKin κ M' B') :
    ∃ R : RecipeKin κ M B, R.X = R'.X ∧ R.Phi = R'.Phi ∧ R.Rhat = R'.Rhat ∧
      (∀ p : LayerParams, Layer.AmpBound p R ↔ Layer.AmpBound p R') ∧
      (∀ (p : LayerParams) (K' : S4Const), S4Hyp R p K' ↔ S4Hyp R' p K') ∧
      (∀ (Pr : Profiles) (p : LayerParams) (Np : ℝ),
        Layer.FgoodTh Pr p R Np = Layer.FgoodTh Pr p R' Np ∧ Layer.FgoodOm Pr p R Np =
          Layer.FgoodOm Pr p R' Np ∧
          Layer.Ftilde Pr p R Np = Layer.Ftilde Pr p R' Np) ∧
      (∀ (Pr : Profiles) (p : LayerParams) (Np tv tm : ℝ) (Csz : ℕ → ℝ) (Csh : ℝ),
        Layer.StageOutput Pr p B R Np tv tm Csz Csh ↔
        Layer.StageOutput Pr p B' R' Np tv tm Csz Csh) := by
  subst hM; subst hB
  exact ⟨R', rfl, rfl, rfl, fun _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl, fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩,
    fun _ _ _ _ _ _ _ ↦ Iff.rfl⟩

/-- A recipe matches layer `m` of `T` up to `s` exactly when its recast matches layer `m` of `S`, if
the two towers have the same phase and propagators there. -/
private theorem stagePDE_transport_aux_kin {κ : ℝ} {Pr : Profiles} (S T : TowerData κ Pr)
    (m : ℕ) (s : ℝ)
    (R : RecipeKin κ (T.P m).M (T.bg m s)) (R' : RecipeKin κ (S.P m).M (S.bg m s))
    (hX : R.X = R'.X) (hΦ : R.Phi = R'.Phi) (hRh : R.Rhat = R'.Rhat) (htIn : T.tIn m = S.tIn m)
    (hXf : ∀ t' ∈ Icc (S.tIn m) s, T.X m t' = S.X m t')
    (hPhi : ∀ u ∈ Icc (S.tIn m) s, ∀ t' ∈ Icc (S.tIn m) s, T.Phi m t' u = S.Phi m t' u)
    (hRhat : ∀ u ∈ Icc (S.tIn m) s, ∀ t' ∈ Icc (S.tIn m) s, T.Rhat m t' u = S.Rhat m t' u) :
    (T.IsKinOn m s R ↔ S.IsKinOn m s R') := by
  constructor
  · intro hR
    refine ⟨fun t' ht' x ↦ ?_, fun u hu t' ht' ↦ ?_, fun u hu t' ht' ↦ ?_⟩
    · rw [← hX, hR.X_eq t' (htIn ▸ ht') x, hXf t' ht']
    · rw [← hΦ, hR.Phi_eq u (htIn ▸ hu) t' (htIn ▸ ht'), hPhi u hu t' ht']
    · rw [← hRh, hR.Rhat_eq u (htIn ▸ hu) t' (htIn ▸ ht'), hRhat u hu t' ht']
  · intro hR
    refine ⟨fun t' ht' x ↦ ?_, fun u hu t' ht' ↦ ?_, fun u hu t' ht' ↦ ?_⟩
    · rw [htIn] at ht'
      rw [hX, hR.X_eq t' ht' x, hXf t' ht']
    · rw [htIn] at hu ht'
      rw [hΦ, hR.Phi_eq u hu t' ht', hPhi u hu t' ht']
    · rw [htIn] at hu ht'
      rw [hRh, hR.Rhat_eq u hu t' ht', hRhat u hu t' ht']

/-- The partial differential equation records pass to every tower that agrees up to stage `K`. -/
private theorem stagePDE_transport {κ : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ) (S T : TowerData κ Pr)
    (K : ℕ) (h : S.AgreesUpTo T K) (hmono : StrictMonoOn S.t {i | i ≤ K}) (h0 : 0 ≤ S.t 0)
    (k : ℕ) (hk : k ≤ K) (s : ℝ) (hs : s ≤ S.t K) (hp : StagePDE Cg S k s) :
    StagePDE Cg T k s := by
  obtain ⟨-, -, -, hbg, -, -⟩ := glue_pins S T K h hmono h0
  obtain ⟨hsc, -, -, -⟩ := BoussinesqBlowup.TowerEstimates.TowerData.agrees_scalars S T K h hmono
  have htle : ∀ i, i ≤ K → S.t i ≤ S.t K :=
    fun i hi ↦ hmono.monotoneOn (by simpa using hi) (by simp) hi
  intro m hm1 hm2
  obtain ⟨⟨R', hR', hamp, K', hs4, hgau, hglob⟩, hforce⟩ := hp m hm1 hm2
  have hPm : T.P m = S.P m := (h.params m (by omega)).1
  have hNm : T.N (m - 1) = S.N (m - 1) := (hsc (m - 1) (by omega)).2.2.2.1
  have htIn : T.tIn m = S.tIn m := by unfold TowerData.tIn; exact (h.times (m - 1) (by omega)).1
  have htInle : S.tIn m ≤ S.t K := by unfold TowerData.tIn; exact htle (m - 1) (by omega)
  have hBm : T.bg m s = S.bg m s := hbg m (by omega) htInle s hs
  have hXf : ∀ t' ∈ Icc (S.tIn m) s, T.X m t' = S.X m t' :=
    fun t' ht' ↦ (h.fields m (by omega) t' (ht'.2.trans hs)).2.2.2
  have hPhi : ∀ u ∈ Icc (S.tIn m) s, ∀ t' ∈ Icc (S.tIn m) s, T.Phi m t' u = S.Phi m t' u :=
    fun u hu t' ht' ↦ (h.kin m (by omega) u (hu.2.trans hs) t' (ht'.2.trans hs)).1
  have hRhat : ∀ u ∈ Icc (S.tIn m) s, ∀ t' ∈ Icc (S.tIn m) s, T.Rhat m t' u = S.Rhat m t' u :=
    fun u hu t' ht' ↦ (h.kin m (by omega) u (hu.2.trans hs) t' (ht'.2.trans hs)).2
  have hMeq : (T.P m).M = (S.P m).M := by rw [hPm]
  constructor
  · obtain ⟨R, hX, hΦ, hRh, hA, hS4, -, -⟩ := stagePDE_transport_aux_cast hMeq hBm R'
    have hkin : T.IsKinOn m s R :=
      (stagePDE_transport_aux_kin S T m s R R' hX hΦ hRh htIn hXf hPhi hRhat).2 hR'
    refine ⟨R, hkin, ?_, K', ?_, ?_, ?_⟩
    · rw [hA]; rw [hPm]; exact hamp
    · rw [hS4]; rw [hPm]; exact hs4
    · rw [hPm, hBm, hNm]; exact hgau
    · rw [hBm, hPm]; exact hglob
  · intro R hR t ht
    obtain ⟨R'', hX, hΦ, hRh, -, -, hF, -⟩ := stagePDE_transport_aux_cast hMeq.symm hBm.symm R
    have hkin : S.IsKinOn m s R'' :=
      (stagePDE_transport_aux_kin S T m s R R'' hX.symm hΦ.symm hRh.symm htIn hXf hPhi hRhat).1 hR
    rw [htIn] at ht
    have hf := hforce R'' hkin t ht
    obtain ⟨f1, f2, f3⟩ := hF Pr (S.P m) (S.N (m - 1))
    rw [f1, f2, f3, hX] at hf
    simp only [hPm, hNm]
    exact hf

/-- The size records pass to every tower that agrees up to stage `K`. -/
theorem stageSizes_transport {κ : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ) (S T : TowerData κ Pr) (K : ℕ)
    (h : S.AgreesUpTo T K) (hmono : StrictMonoOn S.t {i | i ≤ K}) (k : ℕ) (hk : k ≤ K) (s : ℝ)
    (hs : s ≤ S.t K) (hp : StageSizes Cg S k s) :
    StageSizes Cg T k s := by
  obtain ⟨hsc, -, -, -⟩ := BoussinesqBlowup.TowerEstimates.TowerData.agrees_scalars S T K h hmono
  have htle : ∀ i, i ≤ K → S.t i ≤ S.t K :=
    fun i hi ↦ hmono.monotoneOn (by simpa using hi) (by simp) hi
  intro i hi1 hi2 R hR
  have hPi : T.P i = S.P i := (h.params i (by omega)).1
  have hNi : T.N (i - 1) = S.N (i - 1) := (hsc (i - 1) (by omega)).2.2.2.1
  have hti : T.t i = S.t i := (h.times i (by omega)).1
  have htIn : T.tIn i = S.tIn i := by unfold TowerData.tIn; exact (h.times (i - 1) (by omega)).1
  have htInle : S.tIn i ≤ S.t K := by unfold TowerData.tIn; exact htle (i - 1) (by omega)
  have hBi : T.bg i s = S.bg i s := bg_eq_of_agrees S T K h i (by omega) htInle s hs
  have hXf : ∀ t' ∈ Icc (S.tIn i) s, T.X i t' = S.X i t' :=
    fun t' ht' ↦ (h.fields i (by omega) t' (ht'.2.trans hs)).2.2.2
  have hPhi : ∀ u ∈ Icc (S.tIn i) s, ∀ t' ∈ Icc (S.tIn i) s, T.Phi i t' u = S.Phi i t' u :=
    fun u hu t' ht' ↦ (h.kin i (by omega) u (hu.2.trans hs) t' (ht'.2.trans hs)).1
  have hRhat : ∀ u ∈ Icc (S.tIn i) s, ∀ t' ∈ Icc (S.tIn i) s, T.Rhat i t' u = S.Rhat i t' u :=
    fun u hu t' ht' ↦ (h.kin i (by omega) u (hu.2.trans hs) t' (ht'.2.trans hs)).2
  have hMeq : (S.P i).M = (T.P i).M := by rw [hPi]
  obtain ⟨R', hX, hΦ, hRh, -, -, -, hSO⟩ := stagePDE_transport_aux_cast hMeq hBi.symm R
  have hkin : S.IsKinOn i s R' :=
    (stagePDE_transport_aux_kin S T i s R R' hX.symm hΦ.symm hRh.symm htIn hXf hPhi hRhat).1 hR
  obtain ⟨tv, htv⟩ := hp i hi1 hi2 R' hkin
  refine ⟨tv, ?_⟩
  simp only [hPi, hNi, hti]
  exact (hSO Pr (S.P i) (S.N (i - 1)) tv (S.t i) _ _).1 htv

/-- Site jet bounds pass to every tower that agrees up to stage `K`. -/
private theorem siteJetBounds_transport {κ : ℝ} {Pr : Profiles} (Cε : ℝ → ℝ) (S T : TowerData κ Pr)
    (K : ℕ) (h : S.AgreesUpTo T K) (hmono : StrictMonoOn S.t {i | i ≤ K}) (h0 : 0 ≤ S.t 0)
    (i : ℕ) (hi : i ≤ K) (s : ℝ) (hs : s ≤ S.t K) (hj : SiteJetBounds S (S.epsJ Cε) i s) :
    SiteJetBounds T (T.epsJ Cε) i s := by
  obtain ⟨-, hsite, -, -, -, -⟩ := glue_pins S T K h hmono h0
  obtain ⟨hsc, -, -, -⟩ := BoussinesqBlowup.TowerEstimates.TowerData.agrees_scalars S T K h hmono
  obtain ⟨-, hxi, -, -, hTheta, hOmega, hAgrad, -, -⟩ := hsite i hi s hs
  obtain ⟨hθL, homL, huL, -⟩ := h.fields i hi s hs
  have hσ : T.sigmaFlat i = S.sigmaFlat i := (hsc i hi).2.2.2.2.2.2.2.1
  have heps : T.epsJ Cε i = S.epsJ Cε i := by
    unfold TowerData.epsJ TowerData.gaugeJ
    rw [(hsc i hi).2.2.2.1, (hsc i hi).2.2.1]
  obtain ⟨h1, h2, h3, h4, h5⟩ := hj
  refine ⟨by rw [hθL]; exact h1, by rw [huL]; exact h2, ?_, ?_, by rw [hθL, huL, homL]; exact h5⟩
  · rw [hθL, hTheta, hxi, heps, hAgrad]; exact h3
  · rw [huL, hOmega, hxi, heps, hσ]; exact h4

/-- The stage conditions of a stage pass to every tower that agrees one stage further. -/
theorem stageCond_transport {κ : ℝ} {Pr : Profiles} (S T : TowerData κ Pr) (k : ℕ)
    (h : S.AgreesUpTo T (k + 1)) (hmono : StrictMonoOn S.t {i | i ≤ k + 1}) (h0 : 0 ≤ S.t 0)
    (t' : ℝ) (ht' : t' ∈ Icc (S.t k) (S.t (k + 1))) (hc : StageCond S S k t') :
    StageCond T T k t' := by
  obtain ⟨hψd, hpt, hcl, -, -, -⟩ := glue_pins S T (k + 1) h hmono h0
  obtain ⟨hsc, hss, -, -⟩ :=
    BoussinesqBlowup.TowerEstimates.TowerData.agrees_scalars S T (k + 1) h hmono
  have ht : ∀ i, i ≤ k + 1 → T.t i = S.t i := fun i hi ↦ (h.times i hi).1
  have htIn : ∀ m, m ≤ k + 2 → T.tIn m = S.tIn m := fun m hm ↦ by
    unfold TowerData.tIn; exact ht (m - 1) (by omega)
  have hP : ∀ i, i ≤ k + 1 → T.P i = S.P i := fun i hi ↦ (hsc i hi).2.2.1
  have hN : ∀ i, i ≤ k + 1 → T.N i = S.N i := fun i hi ↦ (hsc i hi).2.2.2.1
  have hAflat : ∀ i, i ≤ k + 1 → T.Aflat i = S.Aflat i := fun i hi ↦ (hsc i hi).2.2.2.2.1
  have hrho : ∀ i, i ≤ k + 1 → T.rho i = S.rho i := fun i hi ↦ (hsc i hi).2.2.2.2.2.2.1
  have hσ : ∀ i, i ≤ k + 1 → T.sigmaFlat i = S.sigmaFlat i := fun i hi ↦ (hsc i hi).2.2.2.2.2.2.2.1
  have hψ0 : ∀ i, i ≤ k + 1 → T.psi0 i = S.psi0 i := fun i hi ↦ (hsc i hi).2.2.2.2.2.2.2.2
  have hle : t' ≤ S.t (k + 1) := ht'.2
  have hxi : ∀ m, m ≤ k + 1 → ∀ u, u ≤ t' → T.xi m u = S.xi m u :=
    fun m hm u hu ↦ (hpt m hm u (hu.trans hle)).2.1
  have hΩ : ∀ m, m ≤ k + 1 → ∀ u, u ≤ t' → T.Omega m u = S.Omega m u := fun m hm u hu ↦
    (hpt m hm u (hu.trans hle)).2.2.2.2.2.1
  have hA : ∀ m, m ≤ k + 1 → ∀ u, u ≤ t' → T.Agrad m u = S.Agrad m u := fun m hm u hu ↦
    (hpt m hm u (hu.trans hle)).2.2.2.2.2.2.1
  have hτ : ∀ m, m ≤ k + 1 → ∀ u, u ≤ t' → T.tauTilt m u = S.tauTilt m u := fun m hm u hu ↦
    (hpt m hm u (hu.trans hle)).2.2.2.2.2.2.2.2
  have hck : ∀ m, m ≤ k → ∀ u, u ≤ t' → T.clock m u = S.clock m u := fun m hm u hu ↦
    ((hcl m (by omega)).2 u (hu.trans hle)).1
  have hδ : ∀ m, m ≤ k → ∀ u, u ≤ t' → T.delta m u = S.delta m u := fun m hm u hu ↦
    ((hcl m (by omega)).2 u (hu.trans hle)).2
  have hΦ : ∀ m, m ≤ k + 1 → ∀ u, u ≤ t' → ∀ v, v ≤ t' → T.Phi m u v = S.Phi m u v :=
    fun m hm u hu v hv ↦
    (h.kin m hm v (hv.trans hle) u (hu.trans hle)).1
  have hcore : ∀ m, m + 1 ≤ k → S.WindowsBcore m (S.tIn m) t' → T.WindowsBcore m (T.tIn m) t' := by
    intro m hm hW
    rw [htIn m (by omega)]
    refine ⟨fun u hu hg ↦ ?_, fun u hu hg ↦ ?_, fun u hu v hv ↦ ?_, fun u hu hg ↦
        ?_, fun u hu hg ↦ ?_,
      fun h1 u hu v hv hg ↦ ?_⟩
    · rw [ht (m + 1) (by omega)] at hg; rw [hck m (by omega) u hu.2]; exact hW.clock u hu hg
    · rw [ht (m + 1) (by omega)] at hg; rw [hδ m (by omega) u hu.2,
          hψ0 (m + 1) (by omega)]; exact hW.angle u hu hg
    · rw [ht (m + 1) (by omega)] at hv
      rw [hδ m (by omega) u hu.2, hδ m (by omega) v (hv.2.trans hu.2), hψ0 (m + 1) (by omega)]
      exact hW.angle_mono u hu v hv
    · rw [ht m (by omega)] at hg; rw [hA m (by omega) u
          hu.2, hAflat m (by omega)]; exact hW.grad u hu hg
    · rw [ht (m + 1) (by omega)] at hg; rw [hτ m (by omega) u hu.2,
          hψ0 (m + 1) (by omega)]; exact hW.tilt u hu hg
    · rw [htIn m (by omega)] at hg
      rw [hΦ m (by omega) u hu.2 v hv.2, hψ0 m (by omega)]; exact hW.deform h1 u hu v hv hg
  obtain ⟨hWB, hWc, hL, hΩk, hAk, hsup⟩ := hc
  refine ⟨fun m hm2 ↦ ?_, fun m hm1 ↦ hcore m (by omega) (hWc m hm1), fun m h1 hm ↦
      ⟨?_, fun hm1 ↦ ?_⟩,
    fun u hu ↦ ?_, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · refine ⟨hcore m (by omega) (hWB m hm2).toWindowsBcore, fun u hu hg ↦ ?_⟩
    rw [htIn m (by omega)] at hu
    rw [ht (m + 2) (by omega)] at hg
    rw [hrho (m + 1) (by omega), hδ m (by omega) u hu.2, hδ (m + 1) (by omega) u hu.2]
    exact (hWB m hm2).ratio u hu hg
  · have hI := (hL m h1 hm).1
    rw [htIn m (by omega)]
    refine ⟨fun u hu hg ↦ ?_, fun u hu hg ↦ ?_, fun u hu ↦ ?_, fun u hu v hv ↦ ?_⟩
    · rw [ht m (by omega)] at hg; rw [hAflat m (by omega),
          hA m (by omega) u hu.2]; exact hI.A_window u hu hg
    · rw [ht m (by omega)] at hg; rw [hΩ m (by omega) u
          hu.2, hσ m (by omega)]; exact hI.Omega_le u hu hg
    · rw [hxi m (by omega) u hu.2, hP m (by omega), hN m (by omega)]; exact hI.stretch u hu
    · rw [hΦ m (by omega) v hv.2 u hu.2, hP m (by omega)]; exact hI.deform u hu v hv
  · have hAb := (hL m h1 hm).2 hm1
    rw [ht (m + 1) (by omega)]
    refine ⟨fun u hu ↦ ?_⟩
    rw [hτ m (by omega) u hu.2, hψ0 (m + 1) (by omega)]; exact hAb.tilt u hu
  · rw [ht k (by omega)] at hu
    rw [hσ k (by omega), hΩ k (by omega) u hu.2]; exact hΩk u hu
  · rw [ht k (by omega)] at hu
    rw [hA k (by omega) u hu.2, hAflat k (by omega)]; exact hAk u hu
  · rw [ht k (by omega)] at hu
    rw [(hψd u (hu.2.trans hle)).1, Finset.sum_congr rfl fun j hj ↦ by
      rw [(hss j (by have := (Finset.mem_Icc.1 hj).2; omega)).2]]
    exact hsup u hu

/-- After the manoeuvre has started, every slow time up to `slow k t` corresponds to a time at most
`t`. -/
private theorem stageDrive_transport_aux_ofSlow {κ : ℝ} {Pr : Profiles} (S : TowerData κ Pr)
    (k : ℕ) {t' s' : ℝ}
    (hms : S.manStart (k + 1) ≤ t') (hs' : s' ∈ Icc 0 (S.slow k t')) : S.ofSlow k s' ≤ t' := by
  have hsl : S.slow k t' = S.varpiS k * (t' - S.manStart (k + 1)) := by rfl
  unfold TowerData.ofSlow
  rw [hsl] at hs'
  rcases lt_or_ge 0 (S.varpiS k) with hpos | hnp
  · have h1 : s' / S.varpiS k ≤ t' - S.manStart (k + 1) := by
      rw [div_le_iff₀ hpos]; linarith [hs'.2]
    linarith
  · have h1 : S.varpiS k * (t' - S.manStart (k + 1)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hnp (by linarith)
    have h0 : s' = 0 := le_antisymm (hs'.2.trans h1) hs'.1
    rw [h0, zero_div, add_zero]; exact hms

/-- The drive records of a stage pass to every tower that agrees one stage further. -/
theorem stageDrive_transport {κ : ℝ} {Pr : Profiles} (S T : TowerData κ Pr) (k : ℕ)
    (h : S.AgreesUpTo T (k + 1)) (hmono : StrictMonoOn S.t {i | i ≤ k + 1}) (h0 : 0 ≤ S.t 0)
    (t' : ℝ) (ht' : t' ∈ Icc (S.t k) (S.t (k + 1))) (hd : StageDrive S S k t') :
    StageDrive T T k t' := by
  obtain ⟨hψd, hpt, -, -, -, hch⟩ := glue_pins S T (k + 1) h hmono h0
  obtain ⟨hsc, -, -, -⟩ := BoussinesqBlowup.TowerEstimates.TowerData.agrees_scalars S T
      (k + 1) h hmono
  have ht : ∀ i, i ≤ k + 1 → T.t i = S.t i := fun i hi ↦ (h.times i hi).1
  have hms : T.manStart (k + 1) = S.manStart (k + 1) := (h.times (k + 1) le_rfl).2
  have hψ0 : T.psi0 (k + 1) = S.psi0 (k + 1) := (hsc (k + 1) le_rfl).2.2.2.2.2.2.2.2
  have hσ : T.sigmaFlat (k - 1) = S.sigmaFlat (k - 1) := (hsc (k - 1) (by omega)).2.2.2.2.2.2.2.1
  obtain ⟨hchC, hslow⟩ := hch k le_rfl
  have hxi : ∀ m, m ≤ k + 1 → ∀ u, u ≤ S.t (k + 1) → T.xiN m u = S.xiN m u :=
    fun m hm u hu ↦ (hpt m hm u hu).1
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ := hd
  refine ⟨fun hk hlt ↦ ?_, fun hmst hall ↦ ?_, fun hmst hex ↦ ?_, ?_, fun hmst ↦
      ?_, fun hk hmst ↦ ?_,
    fun u hu ↦ ?_, fun u hu hmsu hsl ↦ ?_, fun u hu ↦ ?_⟩
  · rw [ht k (by omega), hσ]; rw [hms] at hlt; exact d1 hk hlt
  · rw [hms] at hmst
    obtain ⟨-, hof, hsl⟩ := hslow (hmst.trans ht'.2)
    rw [hsl]
    refine d2 hmst fun s' hs' ↦ ?_
    have h1 := hall s' (by rw [hsl]; exact hs')
    have hle : S.ofSlow k s' ≤ S.t (k + 1) :=
      (stageDrive_transport_aux_ofSlow S k hmst hs').trans ht'.2
    rw [hψ0, hof, hchC _ hle] at h1
    exact h1
  · rw [hms] at hmst
    obtain ⟨-, hof, hsl⟩ := hslow (hmst.trans ht'.2)
    rw [hψ0, hchC t' ht'.2]
    refine d3 hmst ?_
    obtain ⟨s', hs', he⟩ := hex
    rw [hsl] at hs'
    have hle : S.ofSlow k s' ≤ S.t (k + 1) :=
      (stageDrive_transport_aux_ofSlow S k hmst hs').trans ht'.2
    rw [hψ0, hof, hchC _ hle] at he
    exact ⟨s', hs', he⟩
  · rw [hxi (k + 1) le_rfl t' ht'.2, hxi k (by omega) t' ht'.2]; exact d4
  · rw [hms] at hmst; rw [hchC t' ht'.2]; exact d5 hmst
  · rw [hms] at hmst ⊢; rw [ht k (by omega), hσ]; exact d6 hk hmst
  · rw [ht k (by omega)] at hu
    rw [hchC u (hu.2.trans ht'.2), hms, hψ0]; exact d7 u hu
  · rw [ht k (by omega)] at hu
    rw [hms] at hmsu
    obtain ⟨-, -, hsl'⟩ := hslow (hmsu.trans (hu.2.trans ht'.2))
    rw [hsl'] at hsl
    rw [hchC u (hu.2.trans ht'.2)]; exact d8 u hu hmsu hsl
  · rw [ht k (by omega)] at hu
    rw [(hψd u (hu.2.trans ht'.2)).2]; exact d9 u hu

/-- Towers that agree one stage further have the same tilt, slow clock, times, level factor and the
same parent and child readings up to the end of the stage. -/
private theorem slotbox_transport_aux_dict {κ : ℝ} {Pr : Profiles} (S T : TowerData κ Pr) (k : ℕ)
    (h : S.AgreesUpTo T (k + 1)) (hmono : StrictMonoOn S.t {i | i ≤ k + 1}) (h0 : 0 ≤ S.t 0)
    (hms : S.manStart (k + 1) ≤ S.t (k + 1)) :
    T.psi0 (k + 1) = S.psi0 (k + 1) ∧ T.varpiS k = S.varpiS k ∧ (∀ s, T.ofSlow k s = S.ofSlow k s) ∧
    (∀ t', T.slow k t' = S.slow k t') ∧ T.manStart (k + 1) = S.manStart (k + 1) ∧
    T.t (k + 1) = S.t (k + 1) ∧
    T.Aflat4 (k + 1) = S.Aflat4 (k + 1) ∧ T.levelScale k = S.levelScale k ∧
    ∀ u, u ≤ S.t (k + 1) → T.xiN k u = S.xiN k u ∧ T.xiN (k + 1) u = S.xiN (k + 1) u ∧
    T.Agrad k u = S.Agrad k u ∧
      T.Omega k u = S.Omega k u ∧ T.childC k u = S.childC k u ∧ T.Glt (k + 1) u = S.Glt (k + 1) u ∧
      T.Dlt k u = S.Dlt k u ∧ T.Dlt (k + 1) u = S.Dlt (k + 1) u ∧ T.growth (k + 1) u =
        S.growth (k + 1) u ∧
      T.whatD (k + 1) u = S.whatD (k + 1) u ∧ T.tauTilt k u = S.tauTilt k u := by
  obtain ⟨-, hpt, -, hbg, -, hch⟩ := glue_pins S T (k + 1) h hmono h0
  obtain ⟨hsc, -, -, -⟩ := BoussinesqBlowup.TowerEstimates.TowerData.agrees_scalars S T
      (k + 1) h hmono
  have ht : ∀ i, i ≤ k + 1 → T.t i = S.t i := fun i hi ↦ (h.times i hi).1
  have hmsE : T.manStart (k + 1) = S.manStart (k + 1) := (h.times (k + 1) le_rfl).2
  have hψ0 : T.psi0 (k + 1) = S.psi0 (k + 1) := (hsc (k + 1) le_rfl).2.2.2.2.2.2.2.2
  have htle : ∀ i, i ≤ k + 1 → S.t i ≤ S.t (k + 1) := fun i hi ↦
    hmono.monotoneOn (by simpa using hi) (by simp) hi
  have htIn : ∀ m, m ≤ k + 2 → T.tIn m = S.tIn m := fun m hm ↦ by
    unfold TowerData.tIn; exact ht (m - 1) (by omega)
  have htInle : ∀ m, m ≤ k + 2 → S.tIn m ≤ S.t (k + 1) := fun m hm ↦ by
    unfold TowerData.tIn; exact htle (m - 1) (by omega)
  obtain ⟨hchC, hslow⟩ := hch k le_rfl
  obtain ⟨hϖ, hof, hsl⟩ := hslow hms
  have hG : ∀ m, m ≤ k + 2 → ∀ u, u ≤ S.t (k + 1) → T.Glt m u = S.Glt m u := fun m hm u hu ↦ by
    unfold TowerData.Glt; rw [hbg m hm (htInle m hm) u hu]
  have hD : ∀ m, m ≤ k + 2 → ∀ u, u ≤ S.t (k + 1) → T.Dlt m u = S.Dlt m u := fun m hm u hu ↦ by
    unfold TowerData.Dlt; rw [hbg m hm (htInle m hm) u hu]
  have hA4 : T.Aflat4 (k + 1) = S.Aflat4 (k + 1) := by
    unfold TowerData.Aflat4
    rw [htIn (k + 1) (by omega), hG (k + 1) (by omega) _ (htInle (k + 1) (by omega))]
  have hxi : ∀ m, m ≤ k + 1 → ∀ u, u ≤ S.t (k + 1) → T.xiN m u = S.xiN m u :=
    fun m hm u hu ↦ (hpt m hm u hu).1
  have hlam : T.levelScale k = S.levelScale k := by
    unfold TowerData.levelScale
    rw [hmsE, (hpt k (by omega) _ hms).2.2.2.2.2.2.1, hA4, hxi (k + 1) le_rfl _ hms,
        hxi k (by omega) _ hms]
  refine ⟨hψ0, hϖ, hof, hsl, hmsE, ht (k + 1) le_rfl, hA4, hlam, fun u hu ↦ ?_⟩
  obtain ⟨hx0, -, -, -, -, hΩ0, hA0, -, hτ0⟩ := hpt k (by omega) u hu
  obtain ⟨hx1, -, hg1, hw1, -, -, -, -, -⟩ := hpt (k + 1) le_rfl u hu
  exact ⟨hx0, hx1, hA0, hΩ0, hchC u hu, hG (k + 1) (by omega) u hu, hD k (by omega) u hu,
      hD (k + 1) (by omega) u hu,
    hg1, hw1, hτ0⟩

/-- Towers that agree one stage further have the same realised dressing errors, reduced state and
tilt at every slow time of the manoeuvre. -/
private theorem slotbox_transport_aux_slots {κ : ℝ} {Pr : Profiles} (S T : TowerData κ Pr) (k : ℕ)
    (h : S.AgreesUpTo T (k + 1)) (hmono : StrictMonoOn S.t {i | i ≤ k + 1}) (h0 : 0 ≤ S.t 0)
    (hms : S.manStart (k + 1) ≤ S.t (k + 1)) (s : ℝ) (hs : s ∈ Icc 0 (S.slow k (S.t (k + 1)))) :
    T.realEps1 k s = S.realEps1 k s ∧ T.realEps2 k s = S.realEps2 k s ∧
    T.realEps3 k s = S.realEps3 k s ∧
    T.realLam k s = S.realLam k s ∧ T.realEta k s = S.realEta k s ∧ T.zOf k s = S.zOf k s ∧
    T.tauTilt k (T.ofSlow k s) = S.tauTilt k (S.ofSlow k s) := by
  obtain ⟨hψ0, hϖ, hof, _, hmsE, -, hA4, hlam, hpt⟩ :=
    slotbox_transport_aux_dict S T k h hmono h0 hms
  have hu : S.ofSlow k s ≤ S.t (k + 1) := stageDrive_transport_aux_ofSlow S k hms hs
  obtain ⟨hx0, hx1, hA, hΩ, hC, hG, hD0, hD1, hg, hw, hτ⟩ := hpt _ hu
  obtain ⟨-, -, hAm, hΩm, -, -, -, -, -, -, -⟩ := hpt _ hms
  have e1 : T.realEps1 k s = S.realEps1 k s := by
    unfold TowerData.realEps1; rw [hof, hA, hmsE, hAm]
  have e2 : T.realEps2 k s = S.realEps2 k s := by
    unfold TowerData.realEps2; rw [hof, hA4, hx1, hG, hψ0, hC, hlam, hϖ]
  have e3 : T.realEps3 k s = S.realEps3 k s := by
    unfold TowerData.realEps3; rw [hof, hψ0, hlam, hA4, hx1, hx0, hϖ]
  have e4 : T.realLam k s = S.realLam k s := by
    unfold TowerData.realLam; rw [hof, hx0, hD0, hD1, hϖ]
  have eR : T.realRaw k s = S.realRaw k s := by
    unfold TowerData.realRaw; rw [hof, hx0, hx1, hD0, hD1]
  have e5 : T.realEta k s = S.realEta k s := by
    unfold TowerData.realEta; rw [eR, e4, hψ0, hϖ, hof, hΩ, hmsE, hΩm, hAm, hC]
  have ez : T.zOf k s = S.zOf k s := by
    unfold TowerData.zOf; rw [hof, hC, hΩ, hmsE, hΩm, hAm, hg, hψ0, hlam, hw]
  exact ⟨e1, e2, e3, e4, e5, ez, by rw [hof, hτ]⟩

/-- The bounds on the realised dressing errors pass to every tower that agrees one stage further. -/
theorem slotbox_transport {κ : ℝ} {Pr : Profiles} (S T : TowerData κ Pr) (k : ℕ)
    (h : S.AgreesUpTo T (k + 1)) (hmono : StrictMonoOn S.t {i | i ≤ k + 1}) (h0 : 0 ≤ S.t 0)
    (hms : S.manStart (k + 1) ≤ S.t (k + 1))
    (hb : ∀ s ∈ Icc 0 (S.slow k (S.t (k + 1))),
      |S.realEps1 k s| ≤ 0.0015 ∧ |S.realEps2 k s| ≤ 0.0015 ∧ |S.realEps3 k s| ≤ 0.0015 ∧
          |S.realLam k s| ≤ 3.2e-4 ∧
        |S.realEta k s| ≤ 1e-10) :
    ∀ s ∈ Icc 0 (T.slow k (T.t (k + 1))),
      |T.realEps1 k s| ≤ 0.0015 ∧ |T.realEps2 k s| ≤ 0.0015 ∧ |T.realEps3 k s| ≤ 0.0015 ∧
          |T.realLam k s| ≤ 3.2e-4 ∧
        |T.realEta k s| ≤ 1e-10 := by
  obtain ⟨-, -, -, hsl, -, ht, -⟩ := slotbox_transport_aux_dict S T k h hmono h0 hms
  intro s hs
  rw [hsl, ht] at hs
  obtain ⟨e1, e2, e3, e4, e5, -, -⟩ := slotbox_transport_aux_slots S T k h hmono h0 hms s hs
  rw [e1, e2, e3, e4, e5]
  exact hb s hs

/-- A dressed reduced equation solved by one tower is solved by every tower that agrees with it one
stage further. -/
theorem dress_transport {κ : ℝ} {Pr : Profiles} (S T : TowerData κ Pr) (k : ℕ)
    (h : S.AgreesUpTo T (k + 1)) (hmono : StrictMonoOn S.t {i | i ≤ k + 1}) (h0 : 0 ≤ S.t 0)
    (hms : S.manStart (k + 1) ≤ S.t (k + 1)) (d : ReducedSystem.Dressing)
    (hd : ReducedSystem.SolvesDressedRs (S.psi0 (k + 1)) d (fun s ↦
      S.tauTilt k (S.ofSlow k s) / S.psi0 (k + 1)) (S.zOf k) 0
      (S.slow k (S.t (k + 1)))) :
    ReducedSystem.SolvesDressedRs (T.psi0 (k + 1)) d (fun s ↦
      T.tauTilt k (T.ofSlow k s) / T.psi0 (k + 1)) (T.zOf k) 0
      (T.slow k (T.t (k + 1))) := by
  obtain ⟨hψ0, -, -, hsl, -, ht, -⟩ := slotbox_transport_aux_dict S T k h hmono h0 hms
  rw [hsl, ht, hψ0]
  have heq : ∀ s ∈ Icc 0 (S.slow k (S.t (k + 1))), T.zOf k s = S.zOf k s ∧
      T.tauTilt k (T.ofSlow k s) = S.tauTilt k (S.ofSlow k s) := fun s hs ↦
    (slotbox_transport_aux_slots S T k h hmono h0 hms s hs).2.2.2.2.2
  obtain ⟨hcont, hder⟩ := hd
  refine ⟨hcont.congr fun s hs ↦ (heq s hs).1, fun s hs ↦ ?_⟩
  have hsI : s ∈ Icc 0 (S.slow k (S.t (k + 1))) := ⟨hs.1.le, hs.2.le⟩
  have hev : T.zOf k =ᶠ[𝓝 s] S.zOf k :=
    Filter.eventually_of_mem (Icc_mem_nhds hs.1 hs.2) fun s' hs' ↦ (heq s' hs').1
  have h1 := (hder s hs).congr_of_eventuallyEq hev
  simp only [(heq s hsI).1, (heq s hsI).2]
  exact h1

/-- A tower that agrees with every prefix satisfies `TowerSpec`: each field is read off the prefix
that contains the stage concerned and transported. -/
theorem towerSpec_of_glue {κ : ℝ} {Pr : Profiles} (NStar Cg Cε : ℝ → ℝ) (seq : ℕ → TowerData κ Pr)
    (T : TowerData κ Pr)
    (hagree : ∀ n, 1 ≤ n → (seq n).AgreesUpTo T n)
    (hbase : (seq 1).BaseOK ∧ (seq 1).State Cg 1 ∧ ((seq 1).P 1).β = 1 / 80 ∧
      ((seq 2).P 2).β = 1 / 80 ∧
      (seq 1).base.firstFreeLength / Real.sqrt (κ * (seq 1).base.A0) ≤ Real.log ((seq 1).N 1) ∧
      ((seq 1).base.N0 ≤ Real.log ((seq 1).N 1) ∧ (seq 1).base.A0 ≤ Real.log ((seq 1).N 1) ∧
        Real.sqrt (κ * (seq 1).base.A0) ≤ Real.log ((seq 1).N 1)) ∧
      NStar ((seq 1).P 1).β ≤ (seq 1).N 1 ∧ (seq 1).ChildBuiltAt Cg 1 ∧
      (∃ c : ControlMember flatScheme, (seq 1).IsStageRun flatScheme (seq 1) 0 c (1 / 80)) ∧
      (∀ t' ∈ Icc ((seq 1).t 0) ((seq 1).t 1), StageDrive (seq 1) (seq 1) 0 t') ∧
      (∀ s ∈ Icc 0 ((seq 1).slow 0 ((seq 1).t 1)), |(seq 1).realEps1 0 s| ≤ 0.0015 ∧
        |(seq 1).realEps2 0 s| ≤ 0.0015 ∧
        |(seq 1).realEps3 0 s| ≤ 0.0015 ∧ |(seq 1).realLam 0 s| ≤ 3.2e-4 ∧
            |(seq 1).realEta 0 s| ≤ 1e-10) ∧
      ReducedSystem.SolvesDressedRs ((seq 1).psi0 1) ReducedSystem.Dressing.trivial (fun s ↦
            (seq 1).tauTilt 0 ((seq 1).ofSlow 0 s) / (seq 1).psi0 1)
        ((seq 1).zOf 0) 0 ((seq 1).slow 0 ((seq 1).t 1)))
    (hfacts : ∀ n, 1 ≤ n → StageFacts NStar Cg Cε (seq (n + 1)) n) (hTbase : T.BaseOK)
    (hκ : 0 < κ) (hlogκ : |Real.log κ| ≤ 30) :
    TowerSpec NStar Cg T := by
  obtain ⟨hB1, hS1, hβ1, hβ2, hfree1, hsmall1, hN1, hC1, hrun0, hdrive0, hslot0, hdress0⟩ := hbase
  have hmn : ∀ n, 1 ≤ n → StrictMonoOn (seq n).t {i | i ≤ n} ∧ 0 ≤ (seq n).t 0 ∧
      (seq n).State Cg n ∧ (seq n).BaseOK := by
    intro n hn
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · obtain rfl : n = 1 := by omega
      exact ⟨hS1.1.t_mono, le_of_eq hB1.t_zero.symm, hS1, hB1⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨fS, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, fbase, -, -, -⟩ :=
        hfacts m (by omega)
      exact ⟨fS.1.t_mono, le_of_eq fbase.t_zero.symm, fS, fbase⟩
  have hTt : ∀ n, 1 ≤ n → ∀ i, i ≤ n → T.t i = (seq n).t i :=
    fun n hn i hi ↦ ((hagree n hn).times i hi).1
  have hTP : ∀ n, 1 ≤ n → ∀ i, i ≤ n → T.P i = (seq n).P i :=
    fun n hn i hi ↦ ((hagree n hn).params i hi).1
  have pins : ∀ n, 1 ≤ n → _ :=
    fun n hn ↦ glue_pins (seq n) T n (hagree n hn) (hmn n hn).1 (hmn n hn).2.1
  have sc : ∀ n, 1 ≤ n → _ := fun n hn ↦
    BoussinesqBlowup.TowerEstimates.TowerData.agrees_scalars (seq n) T n (hagree n hn) (hmn n hn).1
  have hlt : ∀ n, T.t n < T.t (n + 1) := by
    intro n
    rw [hTt (n + 1) (by omega) n (by omega), hTt (n + 1) (by omega) (n + 1) le_rfl]
    exact (hmn (n + 1) (by omega)).1 (by simp) (by simp) (Nat.lt_succ_self n)
  have hTmono : StrictMono T.t := strictMono_nat_of_lt_succ hlt
  have hstage : ∀ s, s < T.Tstar → ∃ n, s < T.t n := by
    intro s hs
    by_contra hcon
    push Not at hcon
    have : T.Tstar ≤ s := ciSup_le hcon
    linarith
  have hWB : ∀ (S : TowerData κ Pr) (K : ℕ), S.AgreesUpTo T K →
      StrictMonoOn S.t {i | i ≤ K} → 0 ≤ S.t 0 →
      ∀ m, m + 2 ≤ K → ∀ t', t' ≤ S.t K → S.WindowsB m (S.tIn m) t' →
      T.WindowsB m (T.tIn m) t' := by
    intro S K hA hmo h0 m hm t' ht' hw
    obtain ⟨-, hpt, hcl, -, -, -⟩ := glue_pins S T K hA hmo h0
    obtain ⟨hsK, -, -, -⟩ := BoussinesqBlowup.TowerEstimates.TowerData.agrees_scalars S T K hA hmo
    have htIn : T.tIn m = S.tIn m := by unfold TowerData.tIn; exact (hA.times (m - 1) (by omega)).1
    have ht1 : T.t (m + 1) = S.t (m + 1) := (hA.times (m + 1) (by omega)).1
    have ht2 : T.t (m + 2) = S.t (m + 2) := (hA.times (m + 2) hm).1
    have htm : T.t m = S.t m := (hA.times m (by omega)).1
    have hψ0 : T.psi0 (m + 1) = S.psi0 (m + 1) := (hsK (m + 1) (by omega)).2.2.2.2.2.2.2.2
    have hψm : T.psi0 m = S.psi0 m := (hsK m (by omega)).2.2.2.2.2.2.2.2
    have hAf : T.Aflat m = S.Aflat m := (hsK m (by omega)).2.2.2.2.1
    have hρ : T.rho (m + 1) = S.rho (m + 1) := (hsK (m + 1) (by omega)).2.2.2.2.2.2.1
    rw [htIn]
    obtain ⟨⟨wc, wa, wam, wg, wt, wd⟩, wr⟩ := hw
    refine ⟨⟨fun u hu hle ↦ ?_, fun u hu hle ↦ ?_, fun u hu v hv ↦ ?_, fun u hu hle ↦
        ?_, fun u hu hle ↦ ?_,
      fun h1 u hu v hv hle ↦ ?_⟩, fun u hu hle ↦ ?_⟩
    · rw [((hcl m (by omega)).2 u (hu.2.trans ht')).1]; exact wc u hu (ht1 ▸ hle)
    · rw [((hcl m (by omega)).2 u (hu.2.trans ht')).2, hψ0]; exact wa u hu (ht1 ▸ hle)
    · rw [ht1] at hv
      rw [((hcl m (by omega)).2 u (hu.2.trans ht')).2,
          ((hcl m (by omega)).2 v (hv.2.trans (hu.2.trans ht'))).2, hψ0]
      exact wam u hu v hv
    · rw [(hpt m (by omega) u (hu.2.trans ht')).2.2.2.2.2.2.1, hAf]; exact wg u hu (htm ▸ hle)
    · rw [(hpt m (by omega) u (hu.2.trans ht')).2.2.2.2.2.2.2.2, hψ0]; exact wt u hu (ht1 ▸ hle)
    · rw [(hA.kin m (by omega) v (hv.2.trans ht') u (hu.2.trans ht')).1, hψm]; exact wd h1 u hu v
          hv (htIn ▸ hle)
    · rw [((hcl m (by omega)).2 u (hu.2.trans ht')).2,
          ((hcl (m + 1) hm).2 u (hu.2.trans ht')).2, hρ]
      exact wr u hu (ht2 ▸ hle)
  have hIL : ∀ (S : TowerData κ Pr) (K : ℕ), S.AgreesUpTo T K →
      StrictMonoOn S.t {i | i ≤ K} → 0 ≤ S.t 0 →
      ∀ m, m + 1 ≤ K → ∀ t', t' ≤ S.t K →
        (S.IntervalL m (S.tIn m) t' → T.IntervalL m (T.tIn m) t') ∧
        (S.Abandoned m (S.t (m + 1)) t' → T.Abandoned m (T.t (m + 1)) t') := by
    intro S K hA hmo h0 m hm t' ht'
    obtain ⟨-, hpt, -, -, -, -⟩ := glue_pins S T K hA hmo h0
    obtain ⟨hsK, -, -, -⟩ := BoussinesqBlowup.TowerEstimates.TowerData.agrees_scalars S T K hA hmo
    have htIn : T.tIn m = S.tIn m := by unfold TowerData.tIn; exact (hA.times (m - 1) (by omega)).1
    have ht1 : T.t (m + 1) = S.t (m + 1) := (hA.times (m + 1) (by omega)).1
    have htm : T.t m = S.t m := (hA.times m (by omega)).1
    have hPm : T.P m = S.P m := (hA.params m (by omega)).1
    have hNm : T.N m = S.N m := (hsK m (by omega)).2.2.2.1
    have hAf : T.Aflat m = S.Aflat m := (hsK m (by omega)).2.2.2.2.1
    have hσ : T.sigmaFlat m = S.sigmaFlat m := (hsK m (by omega)).2.2.2.2.2.2.2.1
    have hψ0 : T.psi0 (m + 1) = S.psi0 (m + 1) := (hsK (m + 1) hm).2.2.2.2.2.2.2.2
    rw [htIn, ht1]
    refine ⟨fun hl ↦ ⟨fun u hu hle ↦ ?_, fun u hu hle ↦ ?_, fun u hu ↦ ?_, fun u hu v hv ↦ ?_⟩,
      fun hab ↦ ⟨fun u hu ↦ ?_⟩⟩
    · rw [(hpt m (by omega) u (hu.2.trans ht')).2.2.2.2.2.2.1, hAf]; exact hl.A_window
          u hu (htm ▸ hle)
    · rw [(hpt m (by omega) u (hu.2.trans ht')).2.2.2.2.2.1, hσ]; exact hl.Omega_le u hu (htm ▸ hle)
    · rw [(hpt m (by omega) u (hu.2.trans ht')).2.1, hPm, hNm]; exact hl.stretch u hu
    · rw [(hA.kin m (by omega) u (hu.2.trans ht') v (hv.2.trans ht')).1, hPm]; exact hl.deform
          u hu v hv
    · rw [(hpt m (by omega) u (hu.2.trans ht')).2.2.2.2.2.2.2.2, hψ0]; exact hab.tilt u hu
  refine ⟨⟨hκ, hlogκ⟩, hTbase, fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦
      ?_, fun k hk ↦ ?_,
    fun k hk ↦ ?_, ?_, ?_, ?_, fun m hm ↦ ?_, fun k hk ↦ ?_, ?_, fun k hk t' ht' m hmk ↦ ?_,
    fun k hk t' ht' m hm1 hm2 ↦ ?_, fun k hk t' ht' ↦ ?_, fun m hm ↦ ?_, fun k hk t' ht' ↦
      ?_, fun k t' ht' ↦ ?_,
    fun k s hs ↦ ?_, fun k ↦ ?_, ?_⟩
  · exact state_transport Cg (seq k) T k (hagree k hk) (hmn k hk).2.2.1
  · obtain ⟨-, frun, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hfacts k hk
    obtain ⟨hD, hrun⟩ := frun
    obtain ⟨-, frun2, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ :=
      hfacts (k + 1) (by omega)
    obtain ⟨hD2, hrun2⟩ := frun2
    have hd2 := hrun2.smooth_ends.1
    rw [← hTt (k + 2) (by omega) (k + 1) (by omega)] at hd2
    have hdiff : DifferentiableAt ℝ T.ψ ((seq (k + 1)).t (k + 1)) := by
      rw [← hTt (k + 1) (by omega) (k + 1) le_rfl]
      refine hd2.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds (hlt (k + 1))] with u hu
      exact ((hagree (k + 2) (by omega)).control u
          (by rw [← hTt (k + 2) (by omega) (k + 2) le_rfl]; exact le_of_lt hu))
    have hr := isStageRun_transport (seq (k + 1)) T k (hagree (k + 1) (by omega))
        (hmn (k + 1) (by omega)).1
      (hmn (k + 1) (by omega)).2.1 _ _ hrun hdiff
    have hDs : T.Dsel k = (seq (k + 1)).Dsel k :=
      ((hagree (k + 1) (by omega)).params k (by omega)).2 (by omega)
    refine ⟨⟨by rw [hDs]; exact hD.1, by rw [hDs]; exact hD.2⟩, ?_⟩
    rw [hTP (k + 1) (by omega) (k + 1) le_rfl]
    convert hr using 2
  · obtain ⟨-, -, fp, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hfacts k hk
    have hDs : T.Dsel k = (seq (k + 1)).Dsel k :=
      ((hagree (k + 1) (by omega)).params k (by omega)).2 (by omega)
    rw [hDs, hTt (k + 1) (by omega) (k + 1) le_rfl,
        ((pins (k + 1) (by omega)).2.1 (k + 1) le_rfl _ le_rfl).2.2.2.1]
    exact fp
  · obtain ⟨-, frun, -, fpar, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hfacts k hk
    obtain ⟨hD, hrun⟩ := frun
    have hmsle : (seq (k + 1)).manStart (k + 1) ≤ (seq (k + 1)).t (k + 1) := hrun.tD_gt.2.le
    have hfa : T.frakAman k = (seq (k + 1)).frakAman k := by
      unfold TowerData.frakAman
      rw [((hagree (k + 1) (by omega)).times (k + 1) le_rfl).2,
        ((pins (k + 1) (by omega)).2.1 k (by omega) _ hmsle).2.2.2.2.2.2.1]
    rw [hTP (k + 1) (by omega) (k + 1) le_rfl, hTt (k + 1) (by omega) (k + 1) le_rfl,
      ((pins (k + 1) (by omega)).2.1 (k + 1) le_rfl _ le_rfl).2.2.1, hfa,
        ((sc (k + 1) (by omega)).2.1 (k + 1) (by omega)).1]
    exact fpar
  · obtain ⟨-, -, -, -, fg, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hfacts k hk
    rw [hTP (k + 1) (by omega) (k + 1) le_rfl, hTt (k + 1) (by omega) (k + 1) le_rfl,
      ((pins (k + 1) (by omega)).2.1 (k + 1) le_rfl _ le_rfl).2.2.1,
        ((sc (k + 1) (by omega)).1 k (by omega)).2.2.2.2.2.2.1]
    exact fg
  · obtain ⟨-, -, -, -, -, fl, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hfacts k hk
    rw [hTt (k + 1) (by omega) (k + 1) le_rfl, hTt (k + 1) (by omega) k (by omega),
        (sc (k + 1) (by omega)).2.2.1 k (by omega)]
    exact fl
  · rw [(sc 1 le_rfl).2.2.2, ((sc 1 le_rfl).1 1 le_rfl).2.2.2.1]; exact hfree1
  · refine ⟨Cε, fun k hk ↦ ?_, fun i s hs hsT ↦ ?_⟩
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, fa, -, -, -, -, -, -, -, -⟩ := hfacts k hk
      have h2 : T.Abs10Sched Cε (k + 1 + 1) :=
        tower_prefixes_aux_abs10 Cε (seq (k + 1)) T (k + 1) (fun i hi ↦
          ((sc (k + 1) (by omega)).1 i hi).2.2.1)
          (fun i hi ↦ ((sc (k + 1) (by omega)).1 i hi).2.2.2.1) (fun i hi ↦
            ((sc (k + 1) (by omega)).2.1 i hi).2) fa
      exact ⟨fun j hj ↦ h2.1 j (by omega), fun j hj ↦ h2.2 j (by omega)⟩
    · obtain ⟨n, hn⟩ := hstage s hsT
      have hin : i < n := by
        by_contra hh
        push Not at hh
        have := hTmono.monotone hh
        linarith
      obtain ⟨n', hn'2, hnn'⟩ : ∃ n', 2 ≤ n' ∧ n ≤ n' :=
        ⟨max n 2, le_max_right _ _, le_max_left _ _⟩
      have hsn : s ≤ T.t n' := hn.le.trans (hTmono.monotone hnn')
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, fh, -, -, -, -, -, -, -⟩ :=
        hfacts (n' - 1) (by omega)
      have hn1 : n' - 1 + 1 = n' := by omega
      rw [hn1] at fh
      have hj := fh i (by omega) s ⟨by rw [← hTt n' (by omega) i (by omega)]; exact hs,
        by rw [← hTt n' (by omega) n' le_rfl]; exact hsn⟩
      exact siteJetBounds_transport Cε (seq n') T n' (hagree n' (by omega)) (hmn n' (by omega)).1
        (hmn n' (by omega)).2.1 i (by omega) s (by rw [← hTt n' (by omega) n' le_rfl]; exact hsn) hj
  · rw [(sc 1 le_rfl).2.2.2, ((sc 1 le_rfl).1 1 le_rfl).2.2.2.1]; exact hsmall1
  · rcases Nat.lt_or_ge m 2 with h2 | h2
    · obtain rfl : m = 1 := by omega
      rw [hTP 1 le_rfl 1 le_rfl, ((sc 1 le_rfl).1 1 le_rfl).2.2.2.1]; exact hN1
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      obtain ⟨-, -, -, -, -, -, ft, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ :=
        hfacts k (by omega)
      rw [hTP (k + 1) (by omega) (k + 1) le_rfl,
          ((sc (k + 1) (by omega)).1 (k + 1) le_rfl).2.2.2.1]; exact ft
  · obtain ⟨-, -, -, -, -, -, -, fe, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hfacts k hk
    rw [hTP (k + 1) (by omega) (k + 1) le_rfl]
    exact tower_prefixes_aux_esc NStar κ _ _ _ _ k _
        ((sc (k + 1) (by omega)).1 k (by omega)).2.2.2.2.2.1
      ((sc (k + 1) (by omega)).1 k (by omega)).2.2.2.2.2.2.1 fe
  · refine ⟨?_, ?_, fun n hn ↦ ?_⟩
    · change (T.P 1).β = 1 / 80
      rw [hTP 1 le_rfl 1 le_rfl]; exact hβ1
    · change (T.P 2).β = 1 / 80
      rw [hTP 2 (by omega) 2 le_rfl]; exact hβ2
    · obtain ⟨-, -, -, -, -, -, -, -, fh, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ :=
        hfacts (n + 1) (by omega)
      have fh' := fh (by omega)
      change (SolutionConstruction.Escalation.Esc NStar κ T.frakA T.rho (n + 1)
          ((T.P (n + 1)).β / 2) →
          (T.P (n + 2)).β = (T.P (n + 1)).β / 2) ∧
        (¬ SolutionConstruction.Escalation.Esc NStar κ T.frakA T.rho (n + 1) ((T.P (n + 1)).β / 2) →
          (T.P (n + 2)).β = (T.P (n + 1)).β)
      have hfA := ((sc (n + 2) (by omega)).1 (n + 1) (by omega)).2.2.2.2.2.1
      have hρ := ((sc (n + 2) (by omega)).1 (n + 1) (by omega)).2.2.2.2.2.2.1
      rw [hTP (n + 2) (by omega) (n + 1) (by omega), hTP (n + 2) (by omega) (n + 2) le_rfl]
      exact ⟨fun he ↦ fh'.1 (tower_prefixes_aux_esc NStar κ _ _ _ _ (n + 1) _ hfA.symm hρ.symm he),
        fun he ↦ fh'.2 (fun he' ↦ he (tower_prefixes_aux_esc NStar κ _ _ _ _ (n + 1) _ hfA hρ he'))⟩
  · simp only [TowerData.I, Set.mem_Icc] at ht'
    rcases lt_or_eq_of_le ht'.2 with hlt' | heq
    · obtain ⟨-, -, -, -, -, -, -, -, -, fw, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hfacts k hk
      have hw := fw t' ⟨by rw [← hTt (k + 1) (by omega) k (by omega)]; exact ht'.1,
        by rw [← hTt (k + 1) (by omega) (k + 1) le_rfl]; exact hlt'⟩ m hmk
      exact hWB (seq (k + 1)) (k + 1) (hagree (k + 1) (by omega)) (hmn (k + 1) (by omega)).1
          (hmn (k + 1) (by omega)).2.1
        m (by omega) t' (by rw [← hTt (k + 1) (by omega) (k + 1) le_rfl]; exact ht'.2) hw
    · obtain ⟨-, -, -, -, -, -, -, -, -, fw, -, -, -, -, -, -, -, -, -, -, -, -⟩ :=
        hfacts (k + 1) (by omega)
      have hw := fw t' ⟨by rw [heq, hTt (k + 2) (by omega) (k + 1) (by omega)],
        by rw [heq, ← hTt (k + 2) (by omega) (k + 2) le_rfl]; exact hlt (k + 1)⟩ m (by omega)
      exact hWB (seq (k + 2)) (k + 2) (hagree (k + 2) (by omega)) (hmn (k + 2) (by omega)).1
          (hmn (k + 2) (by omega)).2.1
        m (by omega) t'
          (by rw [heq, ← hTt (k + 2) (by omega) (k + 2) le_rfl]; exact (hlt (k + 1)).le) hw
  · simp only [TowerData.I, Set.mem_Icc] at ht'
    rcases lt_or_eq_of_le ht'.2 with hlt' | heq
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, fo, -, -, -, -, -, -, -, -, -, -, -⟩ := hfacts k hk
      have hmem : t' ∈ Ico ((seq (k + 1)).t k) ((seq (k + 1)).t (k + 1)) :=
        ⟨by rw [← hTt (k + 1) (by omega) k (by omega)]; exact ht'.1,
          by rw [← hTt (k + 1) (by omega) (k + 1) le_rfl]; exact hlt'⟩
      have ht'le : t' ≤ (seq (k + 1)).t (k + 1) := hmem.2.le
      obtain ⟨hL, hAb, -, -⟩ := fo t' hmem m hm1 hm2
      have hpde : StagePDE Cg (seq (k + 1)) k t' :=
        fun m' h1' h2' ↦ ⟨(fo t' hmem m' h1' h2').2.2.1, (fo t' hmem m' h1' h2').2.2.2⟩
      have hpdeT := stagePDE_transport Cg (seq (k + 1)) T (k + 1) (hagree (k + 1) (by omega))
          (hmn (k + 1) (by omega)).1
        (hmn (k + 1) (by omega)).2.1 k (by omega) t' ht'le hpde
      have hil := hIL (seq (k + 1)) (k + 1) (hagree (k + 1) (by omega)) (hmn (k + 1) (by omega)).1
          (hmn (k + 1) (by omega)).2.1
        m (by omega) t' ht'le
      exact ⟨hil.1 hL, fun hmk ↦ hil.2 (hAb hmk), (hpdeT m hm1 hm2).1, (hpdeT m hm1 hm2).2⟩
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, fo, -, -, -, -, -, -, -, -, -, -, -⟩ :=
        hfacts (k + 1) (by omega)
      have hmem : t' ∈ Ico ((seq (k + 2)).t (k + 1)) ((seq (k + 2)).t (k + 2)) :=
        ⟨by rw [heq, hTt (k + 2) (by omega) (k + 1) (by omega)],
          by rw [heq, ← hTt (k + 2) (by omega) (k + 2) le_rfl]; exact hlt (k + 1)⟩
      have ht'le : t' ≤ (seq (k + 2)).t (k + 2) := hmem.2.le
      obtain ⟨hL, hAb, -, -⟩ := fo t' hmem m hm1 (by omega)
      have hpde : StagePDE Cg (seq (k + 2)) (k + 1) t' := fun m' h1' h2' ↦
        ⟨(fo t' hmem m' h1' h2').2.2.1, (fo t' hmem m' h1' h2').2.2.2⟩
      have hpdeT := stagePDE_transport Cg (seq (k + 2)) T (k + 2) (hagree (k + 2) (by omega))
          (hmn (k + 2) (by omega)).1
        (hmn (k + 2) (by omega)).2.1 (k + 1) (by omega) t' ht'le hpde
      have hil := hIL (seq (k + 2)) (k + 2) (hagree (k + 2) (by omega)) (hmn (k + 2) (by omega)).1
          (hmn (k + 2) (by omega)).2.1
        m (by omega) t' ht'le
      exact ⟨hil.1 hL, fun hmk ↦ hil.2 (hAb (by omega)), (hpdeT m hm1 (by omega)).1,
          (hpdeT m hm1 (by omega)).2⟩
  · simp only [TowerData.I, Set.mem_Icc] at ht'
    rcases lt_or_eq_of_le ht'.2 with hlt' | heq
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, fs, -, -, -, -, -, -, -, -, -, -⟩ := hfacts k hk
      have hmem : t' ∈ Ico ((seq (k + 1)).t k) ((seq (k + 1)).t (k + 1)) :=
        ⟨by rw [← hTt (k + 1) (by omega) k (by omega)]; exact ht'.1,
          by rw [← hTt (k + 1) (by omega) (k + 1) le_rfl]; exact hlt'⟩
      exact stageSizes_transport Cg (seq (k + 1)) T (k + 1) (hagree (k + 1) (by omega))
          (hmn (k + 1) (by omega)).1 k (by omega) t' hmem.2.le (fs t' hmem)
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, fc, -, -, -, -, -, -⟩ := hfacts k hk
      rw [heq, hTt (k + 1) (by omega) (k + 1) le_rfl]
      exact stageSizes_transport Cg (seq (k + 1)) T (k + 1) (hagree (k + 1) (by omega))
          (hmn (k + 1) (by omega)).1 k (by omega) _ le_rfl fc.2.1
  · have hmono' : ∀ i, i ≤ m → (seq m).t i ≤ (seq m).t m := fun i hi ↦
      (hmn m hm).1.monotoneOn (by simpa using hi) (by simp) hi
    refine childBuiltAt_transport Cg (seq m) T m (hagree m hm) m hm le_rfl hmono' ?_
    rcases Nat.lt_or_ge m 2 with h2 | h2
    · obtain rfl : m = 1 := by omega
      exact hC1
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, fc, -, -, -, -, -⟩ :=
        hfacts k (by omega)
      exact fc (k + 1) (by omega) le_rfl
  · simp only [TowerData.I, Set.mem_Icc] at ht'
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, fcd, -, -⟩ := hfacts k hk
    have hmem : t' ∈ Icc ((seq (k + 1)).t k) ((seq (k + 1)).t (k + 1)) :=
      ⟨by rw [← hTt (k + 1) (by omega) k (by omega)]; exact ht'.1,
        by rw [← hTt (k + 1) (by omega) (k + 1) le_rfl]; exact ht'.2⟩
    exact stageCond_transport (seq (k + 1)) T k (hagree (k + 1) (by omega))
        (hmn (k + 1) (by omega)).1
      (hmn (k + 1) (by omega)).2.1 t' hmem (fcd t' hmem).1
  · simp only [TowerData.I, Set.mem_Icc] at ht'
    rcases Nat.eq_zero_or_pos k with hk0 | hk
    · subst hk0
      have hmem : t' ∈ Icc ((seq 1).t 0) ((seq 1).t 1) :=
        ⟨by rw [← hTt 1 le_rfl 0 (by omega)]; exact ht'.1,
          by rw [← hTt 1 le_rfl 1 le_rfl]; exact ht'.2⟩
      exact stageDrive_transport (seq 1) T 0 (hagree 1 le_rfl) (hmn 1 le_rfl).1 (hmn 1 le_rfl).2.1
          t' hmem (hdrive0 t' hmem)
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, fcd, -, -⟩ := hfacts k hk
      have hmem : t' ∈ Icc ((seq (k + 1)).t k) ((seq (k + 1)).t (k + 1)) :=
        ⟨by rw [← hTt (k + 1) (by omega) k (by omega)]; exact ht'.1,
          by rw [← hTt (k + 1) (by omega) (k + 1) le_rfl]; exact ht'.2⟩
      exact stageDrive_transport (seq (k + 1)) T k (hagree (k + 1) (by omega))
          (hmn (k + 1) (by omega)).1
        (hmn (k + 1) (by omega)).2.1 t' hmem (fcd t' hmem).2
  · rcases Nat.eq_zero_or_pos k with hk0 | hk
    · subst hk0
      obtain ⟨c0, hc0⟩ := hrun0
      exact slotbox_transport (seq 1) T 0 (hagree 1 le_rfl) (hmn 1 le_rfl).1 (hmn 1 le_rfl).2.1
          hc0.tD_gt.2.le hslot0 s hs
    · obtain ⟨-, ⟨hDk, hrunk⟩, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, fsl, -⟩ :=
        hfacts k hk
      exact slotbox_transport (seq (k + 1)) T k (hagree (k + 1) (by omega))
          (hmn (k + 1) (by omega)).1
        (hmn (k + 1) (by omega)).2.1 hrunk.tD_gt.2.le fsl s hs
  · rcases Nat.eq_zero_or_pos k with hk0 | hk
    · subst hk0
      obtain ⟨c0, hc0⟩ := hrun0
      exact ⟨ReducedSystem.Dressing.trivial, ReducedSystem.flat_parking_exists_triv_aux.1,
          fun _ ↦ rfl, fun h ↦
          absurd h (by omega),
        fun h ↦ absurd h (by omega),
        dress_transport (seq 1) T 0 (hagree 1 le_rfl) (hmn 1 le_rfl).1 (hmn 1 le_rfl).2.1
          hc0.tD_gt.2.le _ hdress0⟩
    · obtain ⟨-, ⟨hDk, hrunk⟩, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, fdr⟩ :=
        hfacts k hk
      obtain ⟨d, hd1, hd2, hd3, hd4⟩ := fdr
      exact ⟨d, hd1, fun h ↦ absurd h (by omega), hd2, hd3,
        dress_transport (seq (k + 1)) T k (hagree (k + 1) (by omega)) (hmn (k + 1) (by omega)).1
          (hmn (k + 1) (by omega)).2.1 hrunk.tD_gt.2.le d hd4⟩
  · obtain ⟨c, hc⟩ := hrun0
    obtain ⟨-, ⟨hD2, hrun2⟩, -⟩ := hfacts 1 le_rfl
    have hd2 := hrun2.smooth_ends.1
    rw [← hTt 2 (by omega) 1 (by omega)] at hd2
    have hdiff : DifferentiableAt ℝ T.ψ ((seq 1).t 1) := by
      rw [← hTt 1 le_rfl 1 le_rfl]
      refine hd2.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds (hlt 1)] with u hu
      exact ((hagree 2 (by omega)).control u
          (by rw [← hTt 2 (by omega) 2 le_rfl]; exact le_of_lt hu))
    refine ⟨c, ?_⟩
    rw [hTP 1 le_rfl 1 le_rfl, hβ1]
    exact isStageRun_transport (seq 1) T 0 (hagree 1 le_rfl) (hmn 1 le_rfl).1
        (hmn 1 le_rfl).2.1 _ _ hc hdiff

/-- Theorem K. Given the analytic rows, the thresholds, the windows and the base stage, there is a
tower satisfying `TowerSpec`. -/
theorem towerExists {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (hNdom : ∀ β : ℝ, 0 < β → Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg β ≤ NStar β)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (hNrow : ∀ β : ℝ, 0 < β → Nrow β ≤ NStar β)
    (hNabs : ∀ β : ℝ, 0 < β → NthrAbs β (Cε β) ≤ NStar β)
    (hCross : CrossRow (Pr := Pr) Cg NStar)
    (hCg : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 8 / β + 4 ≤ Cg β) (hCε : ∀ β : ℝ, Cg β ≤ Cε β)
    (hRows : BackgroundGaugeRows (κ := κ) (Pr := Pr) Cg Nrow ∧ R1primeRow (κ := κ)
      (Pr := Pr) Cg Cε Nrow)
    (hTaylor : ∃ Ct : ℝ → ℝ, (∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 0 ≤ Ct β ∧ Tower.CgLower Ct β ≤ Cg β) ∧
      Tower.TaylorRows (κ := κ) (Pr := Pr) Cg Ct Nrow)
    (hP : PotentialTheoryR2) (hB : BogovskiiAnnulusR2)
    (hBump : tsupport Pr.χc ⊆ Metric.closedBall (0 : R2) 1)
    (hκ : 0 < κ) (hlogκ : |Real.log κ| ≤ 30)
    (hBase : ∃ T₁ : TowerData κ Pr, T₁.BaseOK ∧ T₁.State Cg 1 ∧ NStar (T₁.P 1).β ≤ T₁.N 1 ∧
      T₁.ChildBuiltAt Cg 1 ∧ T₁.base.firstFreeLength / Real.sqrt (κ * T₁.base.A0) ≤
        Real.log (T₁.N 1) ∧
      (T₁.base.N0 ≤ Real.log (T₁.N 1) ∧ T₁.base.A0 ≤ Real.log (T₁.N 1) ∧
        Real.sqrt (κ * T₁.base.A0) ≤ Real.log (T₁.N 1)) ∧
      T₁.SelfRun 1 ∧ T₁.Abs10Sched Cε 2 ∧
      (∀ i, i ≤ 1 → ∀ s ∈ Icc (T₁.t i) (T₁.t 1), SiteJetBounds T₁ (T₁.epsJ Cε) i s) ∧
      SolutionConstruction.Escalation.Esc NStar κ T₁.frakA T₁.rho 1 (1 / 80) ∧
      (∃ c : ControlMember flatScheme, T₁.IsStageRun flatScheme T₁ 0 c (1 / 80)) ∧
      (∀ t' ∈ Icc (T₁.t 0) (T₁.t 1), StageDrive T₁ T₁ 0 t') ∧
      (∀ s ∈ Icc 0 (T₁.slow 0 (T₁.t 1)), |T₁.realEps1 0 s| ≤ 0.0015 ∧ |T₁.realEps2 0 s| ≤ 0.0015 ∧
        |T₁.realEps3 0 s| ≤ 0.0015 ∧ |T₁.realLam 0 s| ≤ 3.2e-4 ∧ |T₁.realEta 0 s| ≤ 1e-10) ∧
      ReducedSystem.SolvesDressedRs (T₁.psi0 1) ReducedSystem.Dressing.trivial (fun s ↦
            T₁.tauTilt 0 (T₁.ofSlow 0 s) / T₁.psi0 1)
        (T₁.zOf 0) 0 (T₁.slow 0 (T₁.t 1)))
    (hW : LandingWindowsW)
    : ∃ T : TowerData κ Pr, TowerSpec NStar Cg T := by
  obtain ⟨seq, h1base, h1S, -, hβ1, hβ2, hN1, hC1, hrun0, hdrive0, hslot0, hdress0, hBall,
      hagree, -, hfacts, hgauge⟩ :=
    tower_prefixes NStar Cg Cε Nrow Kexp hNdom hNuni hNrow hNabs hCross hCg hCε hRows hTaylor hP hB
      hBump hlogκ hBase hW
  have hmono : ∀ n, 1 ≤ n → (seq (n + 1)).t n < (seq (n + 1)).t (n + 1) := by
    intro n hn
    obtain ⟨-, ⟨hD, hrun⟩, -⟩ := hfacts n hn
    exact hrun.tD_gt.1.trans hrun.tD_gt.2
  obtain ⟨T, hTbase, hagT⟩ := tower_glue seq hagree hmono hBall
  exact ⟨T, towerSpec_of_glue NStar Cg Cε seq T hagT
    ⟨h1base, h1S, hβ1, hβ2, (hgauge 1 le_rfl).1, (hgauge 1 le_rfl).2, hN1, hC1, hrun0,
      hdrive0, hslot0, hdress0⟩ hfacts hTbase hκ hlogκ⟩

/-- When each flat value is at least `1e10` times the previous one, the older flat values sum to at
most `2e-10 Aflat j'`. -/
theorem propN_aux_sum {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr) (j : ℕ)
    (hpos : ∀ i, i ≤ j → 0 < T.Aflat i) (hρ : ∀ i, 1 ≤ i → i ≤ j → (1e10 : ℝ) ≤ T.rho i) :
    ∀ j', 1 ≤ j' → j' ≤ j → ∑ i ∈ Finset.range j', T.Aflat i ≤ 2e-10 * T.Aflat j' := by
  intro j' hj1 hj
  have h :=
    (WindowKit.geometric_ladder_sums (fun i ↦ T.Aflat i) j' hj1 (fun i hi ↦ hpos i (hi.trans hj))
    fun i hi1 hi2 ↦ by
      have h := hρ i hi1 (hi2.trans hj)
      unfold TowerData.rho at h
      rwa [le_div_iff₀ (hpos (i - 1) (by omega))] at h).1
  linarith [hpos j' hj]

end Tower
end BoussinesqBlowup
