/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed
import EulerBlowup.StageStep.StepRecordsR.Along
import EulerBlowup.StageStep.NextStage.ChainPde.RowsAndStretching
import EulerBlowup.StageStep.NextStage.NodeRows
import EulerBlowup.StageStep.NextStage.OlderLayerInputs
import EulerBlowup.StageStep.NextStage.StandingFacts.AngleBound

public import EulerBlowup.StageStep.StageFamily.GainCeiling.Caps
public import EulerBlowup.StageStep.NextStage.Statement.Hypotheses

/-!
# Run facts for the stage family

We collect the facts the stage family needs from a run inside the horizon (`hfam_of_Lr_aux_hR3`):
the gain stays below `exp(LamHi - 9)` and every kinematic recipe of layer `k + 1` is in the phase
regime. The flat rates grow by at most a factor `19.1 N_j^(3β_j/4)` per stage
(`hfam_of_Lr_aux_sigmaStep`), the stretching of the node background of layer `k + 1` has
`∫ |μ| ≤ 10⁻⁷` over the run (`hfam_of_Lr_aux_muL1`), and the background gradients `G` and `Glt`
differ by at most `0.01 A_flat` (`hfam_of_Lr_aux_EGc`). At slow time `8/5` the growth of layer
`k + 1` is at most `exp(LamHi)` (`hfam_of_Lr_aux_gain85_LamHi`). The ceiling `TowerData.LamHi`, the
gain bound and the amplitude caps are in `EulerBlowup.StageStep.StageFamily.GainCeiling.Caps`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower
open BoussinesqBlowup.Layer

/-- Growth of the flat rates from one stage to the next: `σ_j ≤ 19.1 N_j^(3β_j/4) σ_{j-1}`. -/
private theorem hfam_of_Lr_aux_sigmaStep {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ)
    (Kc : ThrConsts)
    (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hlogN4 : ∀ j, 1 ≤ j → j ≤ k → 4 ≤ Real.log (T.pl.N j)) (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) :
    T.pl.sigmaFlat j ≤ 19.1 * T.pl.N j ^ (3 / 4 * (T.pl.P j).β) * T.pl.sigmaFlat (j - 1) := by
  have hSR := hD.state.1
  have hκ : 0 < κc := hD.kpos
  have hNjpos : 0 < T.pl.N j := TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl j
  have hNe : Real.exp 1 ≤ T.pl.N j := by
    rw [← Real.le_log_iff_exp_le hNjpos]; linarith [hlogN4 j hj hjk]
  obtain ⟨tv, -, -, -, -, -, -, hΛ, hup32⟩ := hD.state.2.birth j hj hjk
  have hg0 : 0 ≤ T.pl.growth j (T.pl.t j) := (Real.exp_pos _).le.trans hΛ
  have hθ : 0 ≤ (T.pl.P j).thetaPark := (T.pl.P j).thetaPark_pos.le
  have hup : T.pl.growth j (T.pl.t j) * (T.pl.P j).thetaSeed ≤ 64 * (T.pl.P j).thetaPark :=
    hup32.trans (by linarith)
  obtain ⟨hρ, _⟩ := rInputsRing_of_run_aux_rho (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) T Cn k
      hD.state j hj hjk hNe hg0 hup
  have h14 : ∀ m, 1 ≤ m → m ≤ k → 32 * Real.log (1 / (T.pl.P m).β) + 80 ≤
      (T.pl.P m).β * Real.log (T.pl.N m) :=
    fun m hm hmk ↦ (hD.absRing m hm hmk).2.1.abs14
  have hψ := psi0_ge_rpow_of_state T (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cn k hD.state b hD.base
      hκ h14 j hj hjk
  have hNb : 0 < T.pl.N j ^ (-((T.pl.P j).β / 2)) := Real.rpow_pos_of_pos hNjpos _
  have hρ2 : T.pl.rho j ≤ 364.8 * T.pl.N j ^ (3 / 2 * (T.pl.P j).β) := by
    have h1 : 364.8 * T.pl.N j ^ (T.pl.P j).β / T.pl.psi0 j ≤
        364.8 * T.pl.N j ^ (T.pl.P j).β / T.pl.N j ^ (-((T.pl.P j).β / 2)) :=
      div_le_div_of_nonneg_left (by positivity) hNb hψ
    have e : 364.8 * T.pl.N j ^ (T.pl.P j).β / T.pl.N j ^ (-((T.pl.P j).β / 2)) =
        364.8 * T.pl.N j ^ (3 / 2 * (T.pl.P j).β) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hNjpos.le, neg_neg, mul_assoc, ← Real.rpow_add hNjpos]
      ring_nf
    linarith [h1.trans_eq e]
  have hAk1 : 0 < T.pl.Aflat (j - 1) := hSR.Aflat_pos (j - 1) (by omega)
  have hρdef : T.pl.rho j = T.pl.Aflat j / T.pl.Aflat (j - 1) := rfl
  have hAeq : T.pl.Aflat j = T.pl.rho j * T.pl.Aflat (j - 1) := by
    rw [hρdef, div_mul_cancel₀ _ hAk1.ne']
  have hσk1sq : Real.sqrt (κc * T.pl.Aflat (j - 1)) ^ 2 = κc * T.pl.Aflat (j - 1) :=
    Real.sq_sqrt (mul_pos hκ hAk1).le
  have hNγsq : (T.pl.N j ^ (3 / 4 * (T.pl.P j).β)) ^ 2 = T.pl.N j ^ (3 / 2 * (T.pl.P j).β) := by cas
  have hsq : κc * T.pl.Aflat j ≤
      (19.1 * T.pl.N j ^ (3 / 4 * (T.pl.P j).β) * Real.sqrt (κc * T.pl.Aflat (j - 1))) ^ 2 := by
    have e : (19.1 * T.pl.N j ^ (3 / 4 * (T.pl.P j).β) * Real.sqrt (κc * T.pl.Aflat (j - 1))) ^ 2 =
        364.81 * T.pl.N j ^ (3 / 2 * (T.pl.P j).β) * (κc * T.pl.Aflat (j - 1)) := by
      rw [mul_pow, mul_pow, hNγsq, hσk1sq]
      norm_num
    rw [e, hAeq]
    have h0 : 0 ≤ κc * T.pl.Aflat (j - 1) := (mul_pos hκ hAk1).le
    have h3 : 0 ≤ T.pl.N j ^ (3 / 2 * (T.pl.P j).β) := Real.rpow_nonneg hNjpos.le _
    have h7 := mul_le_mul_of_nonneg_right hρ2 h0
    have h8 := mul_nonneg h3 h0
    linarith
  have hrhs0 : 0 ≤ 19.1 * T.pl.N j ^ (3 / 4 * (T.pl.P j).β) *
      Real.sqrt (κc * T.pl.Aflat (j - 1)) := by positivity
  unfold Tower.TowerData.sigmaFlat
  calc Real.sqrt (κc * T.pl.Aflat j)
      ≤ Real.sqrt ((19.1 * T.pl.N j ^ (3 / 4 * (T.pl.P j).β) *
        Real.sqrt (κc * T.pl.Aflat (j - 1))) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = _ := Real.sqrt_sq hrhs0

/-- The flat rate of the previous stage is small against the frequency:
`σ_{j-1} ≤ (log N_j)⁴ / 160000`. -/
private theorem hfam_of_Lr_aux_sigmaPrev {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ)
    (Kc : ThrConsts)
    (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) :
    T.pl.sigmaFlat (j - 1) ≤ Real.log (T.pl.N j) ^ 4 / 160000 := by
  have hSR := hD.state.1
  have h14 := (hD.absRing j hj hjk).2.1.abs14
  have hβ := (T.pl.P j).β_pos
  have hβ' := (T.pl.P j).β_le
  have hlog0 : 0 ≤ Real.log (1 / (T.pl.P j).β) := Real.log_nonneg (by rw [le_div_iff₀ hβ]; linarith)
  have hL80 : 80 ≤ (T.pl.P j).β * Real.log (T.pl.N j) := by linarith
  have hL : 6400 ≤ Real.log (T.pl.N j) := by nlinarith
  have hinvβ : 1 / (5 * (T.pl.P j).β) ≤ Real.log (T.pl.N j) / 400 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  rcases Nat.lt_or_ge j 2 with hj1 | hj2
  · have hj1' : j = 1 := by omega
    subst hj1'
    have hfA0 : T.pl.frakA 0 = 1e5 := by
      unfold Tower.TowerData.frakA
      rw [TowerEstimates.TowerData.schedule_prefix_aux_aflat0]
      exact hD.base.normalisation
    have hσ0 : T.pl.sigmaFlat (1 - 1) = Real.sqrt 1e5 := by
      rw [show (1 - 1 : ℕ) = 0 from rfl]
      unfold Tower.TowerData.sigmaFlat
      rw [← hfA0]
      unfold Tower.TowerData.frakA
      rfl
    rw [hσ0]
    have h317 : Real.sqrt 1e5 ≤ 317 := by cega
    have hL4 : (6400 : ℝ) ^ 4 ≤ Real.log (T.pl.N 1) ^ 4 := pow_le_pow_left₀ (by norm_num) hL 4
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  · obtain ⟨-, -, hfrak, -⟩ := hSR.S7_gauge (j - 1) (by omega) (by omega)
    rw [show j - 1 + 1 = j by omega] at hfrak
    set B : ℝ := Real.log (T.pl.N j) / (5 * (T.pl.P j).β) with hB
    have hB1 : 1 ≤ B := by rw [hB, le_div_iff₀ (by positivity)]; nlinarith
    have hBle : B ≤ Real.log (T.pl.N j) ^ 2 / 400 := by
      rw [hB, div_eq_mul_one_div, show Real.log (T.pl.N j) ^ 2 / 400 =
          Real.log (T.pl.N j) * (Real.log (T.pl.N j) / 400) by ring]
      exact mul_le_mul_of_nonneg_left hinvβ (by linarith)
    have hfrak4 : T.pl.frakA (j - 1) ≤ B ^ 4 := by
      have h1 : B ^ (3.1 : ℝ) ≤ B ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
      have h2 : B ^ (4 : ℝ) = B ^ 4 := by rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
      have h3 : T.pl.frakA (j - 1) ≤ B ^ (3.1 : ℝ) := by rw [hB]; exact hfrak
      rw [← h2]; exact h3.trans h1
    have hB0 : 0 ≤ B := by linarith
    unfold Tower.TowerData.sigmaFlat
    calc Real.sqrt (κc * T.pl.Aflat (j - 1)) =
          Real.sqrt (T.pl.frakA (j - 1)) := by unfold Tower.TowerData.frakA; rfl
      _ ≤ Real.sqrt (B ^ 4) := Real.sqrt_le_sqrt hfrak4
      _ = B ^ 2 := by rw [show B ^ 4 = (B ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      _ ≤ (Real.log (T.pl.N j) ^ 2 / 400) ^ 2 := pow_le_pow_left₀ hB0 hBle 2
      _ = Real.log (T.pl.N j) ^ 4 / 160000 := by ring

set_option maxHeartbeats 800000 in
-- 388211 heartbeats: 67 `omega`, 37 `linarith`, 19 `positivity`; 509-line proof, 40-line statement
/-- The stretching of the node background of layer `k + 1` is tiny over its window: `∫ |μ| ≤ 10⁻⁷`
for every time `w` of the run. -/
private theorem hfam_of_Lr_aux_muL1 {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ)
    (Kc : ThrConsts)
    (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hNR : NodeRowsBound g κc Pr K hK χ₀ hχ η b Cr Cd En EnFloor NEn NCd Nrow)
    (hlogN4 : ∀ j, 1 ≤ j → j ≤ k → 4 ≤ Real.log (T.pl.N j))
    (hμthrR : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
      Real.log (T'.pl.N j) ^ 6 * T'.pl.N j ^ (3 / 4 * (T'.pl.P j).β) *
          (CshRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ *
              Real.log (T'.pl.P j).N ^ CshRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ *
            (T'.pl.P j).N ^ (-2 + 11 / 4 * (T'.pl.P j).β)) ≤ 1e-12 ∧
        Real.log (T'.pl.N j) ^ 6 * T'.pl.N j ^ (3 / 4 * (T'.pl.P j).β) *
          ((T'.gaugeL Cr j ^ 4 + 4 * T'.gaugeL Cr j ^ 2 + T'.gaugeL Cn j + 2) *
            (T'.pl.N j ^ (-2 + 2 * T'.betaL j) * T'.gaugeL Cn j)) ≤ 1e-12 ∧
        Real.log (T'.pl.N j) ^ 6 * T'.pl.N j ^ (3 / 4 * (T'.pl.P j).β) *
          (T'.pl.N j ^ (-4 + 4 * T'.betaL j) * T'.gaugeL Cn j ^ 3) ≤ 1e-12)
    (aPrev' : ℝ) (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrev' t₁)
    (hB' : T'.BaseOKRing Cn b)
    (hreg : T'.RunRegular k t₁)
    (hlamR : NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
      Real.log ((T'.pl.P (k + 1)).N) ∧
      T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
      Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
      T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β) ∧
      5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N))
    (hlenS : t₁ ≤ T.pl.t k + (1.09 / T.pl.sigmaFlat (k - 1) +
      3.75 / (T.pl.steerSched (k + 1) *
        (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ))))
    (htk : T.pl.t k < t₁)
    (hcar : ∀ s ∈ Icc (T.pl.t k) t₁, StageCarried Cn T T' k s)
    (hrecs : ∀ u ∈ Icc (T.pl.t k) t₁, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
      StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
      Tower.StageH2 T'.pl k u)
    : ∀ w ∈ Ioc (T.pl.t k) t₁, ∫ t in (T'.nbg (k + 1) w).tIn..(T'.nbg (k + 1) w).τ,
      |(T'.nbg (k + 1) w).mu t| ≤ 1e-7 := by
  have hSR := hD.state.1
  have hk : 1 ≤ k := hD.hk
  have hκ : 0 < κc := hD.kpos
  obtain ⟨hsc, -, -, hbase⟩ :=
    TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hrun.1.pl hSR.t_mono
  have hPj : ∀ j, j ≤ k → T'.pl.P j = T.pl.P j := fun j hj ↦ (hsc j hj).2.2.1
  have hNj : ∀ j, j ≤ k → T'.pl.N j = T.pl.N j := fun j hj ↦ (hsc j hj).2.2.2.1
  have hβeq : (T'.pl.P (k + 1)).β = βnext := hrun.2.1
  have hNk1 : T'.pl.N (k + 1) = (T'.pl.P (k + 1)).N := by simp [Tower.TowerData.N]
  have hposN : ∀ j, 1 ≤ j → 0 < T'.pl.N j := fun j _ ↦
    TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl j
  have hNst : ∀ j, 1 ≤ j → j ≤ k + 1 → NStar (T'.pl.P j).β ≤ T'.pl.N j :=
    hD.nStar_le_N_succ hrun.1.pl hrun.2.1 hlamR.1
  have hlog2 : ∀ n, 1 ≤ n → n ≤ k → 2 * Real.log (T'.pl.N n) ≤ Real.log (T'.pl.N (n + 1)) :=
    hD.state.1.two_mul_log_N_le_succ hrun.1.pl hlamR.2.1
  have hN1 : T'.pl.N 1 = T.pl.N 1 := hNj 1 hk
  have hlogN4' : ∀ j, 1 ≤ j → j ≤ k + 1 → 4 ≤ Real.log (T'.pl.N j) := by
    intro j hj1 hjk
    rcases Nat.lt_or_ge j (k + 1) with hlt | hge
    · rw [hNj j (by omega)]; exact hlogN4 j hj1 (by omega)
    · have hj : j = k + 1 := by omega
      rw [hj, hNk1]; linarith [hlamR.2.1, hlogN4 k hk le_rfl]
  have htIn : T'.pl.tIn (k + 1) = T.pl.t k := by
    change T'.pl.t (k + 1 - 1) = _
    rw [Nat.add_sub_cancel]; exact (hsc k le_rfl).1
  have ht0 : 0 ≤ T.pl.t k := sfR_book_aux_t_nonneg hSR k le_rfl
  have hlen2 : t₁ - T.pl.t k ≤ 2 :=
    hfam_of_Lr_aux_len2 K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext hD t₁ hlenS
  have hpre2 : ∀ s ∈ Icc (T.pl.t k) t₁, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k s ∧
      StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k s :=
        fun s hs ↦ ⟨(hrecs s hs).1, (hrecs s hs).2.1⟩
  obtain ⟨-, -, -, -, hψOm, -, -⟩ :=
    Tower.state_transport_aux_dict T.pl T'.pl k hrun.1.pl hk hSR.t_zero hSR.t_mono
  have hψ1 : ∀ v ∈ Icc 0 t₁, |deriv T'.pl.ψ v| ≤ 1 :=
    mu_L1_small_parked_ring_aux_psidot Cn T T' k (fun t' ht' ↦ (hψOm t' ht').1) hSR
      (fun s hs ↦ (hcar s hs).1)
  have hC2 := olderBackground_C2_along_run_of_rows (hD := hD) (hNR := hNR) (c := c) (T' := T')
      (t₁ := t₁) (hrun := hrun) (hB' := hB') (hreg := hreg)
    (hcar := hcar) (hpre := hpre2) (hlam := hlamR) (hlogN4 := hlogN4')
  have hrun' := hrun
  obtain ⟨hag, -, -, _, -, -, -, -, -, -, -, -, -, -, -, -, hsteering, -, _, -⟩ := hrun'
  have htin : ∀ m, m ≤ k + 1 → T'.pl.tIn m ≤ T.pl.t k := fun m hm ↦ by
    change T'.pl.t (m - 1) ≤ T.pl.t k
    rw [(hsc (m - 1) (by omega)).1]
    exact hSR.t_mono.monotoneOn (by simp; omega) (by simp) (by omega)
  have hleT : ∀ i j, i ≤ j → j ≤ k → T.pl.t i ≤ T.pl.t j := fun i j hij hj ↦
    hSR.t_mono.monotoneOn (by simpa using hij.trans hj) (by simpa using hj) hij
  have hNPj : ∀ j, 1 ≤ j → T'.pl.N j = (T'.pl.P j).N := fun j hj ↦ by
    simp [Tower.TowerData.N, show j ≠ 0 by omega]
  have hβn0 : 0 < βnext := lt_of_lt_of_le (by positivity) hD.betafloor
  have hβn80 : βnext ≤ 1 / 80 := by
    obtain ⟨_, hβk80, -⟩ := hSR.beta_dyadic k k hk le_rfl le_rfl
    rcases hD.beta with hb | hb <;> rw [hb] <;> linarith
  have hAbsCn : ∀ j, 1 ≤ j → j ≤ k + 1 →
      AbsExplicitRing (T'.pl.P j).β (Cn (T'.pl.P j).β) (T'.pl.N j) Kc := by
    intro j hj hjk
    rcases Nat.lt_or_ge j (k + 1) with hjk' | hjk'
    · rw [hPj j (by omega), hNj j (by omega)]; exact (hD.absRing j hj (by omega)).2.1
    · have hj' : j = k + 1 := by omega
      subst hj'
      have h8 : (0 : ℝ) < 8 / βnext := by positivity
      have hCr0 : 0 < Cr βnext := by have h1 := hD.cg βnext hβn0 hβn80; linarith
      have hCn0 : 0 < Cn βnext := lt_of_lt_of_le hCr0 (hD.cn βnext)
      have hNS : NStarRing (thr4RingOf g K hK Pr Cr χ₀ hχ) Cn Kc βnext ≤ T'.pl.N (k + 1) :=
        ((hD.ndom βnext hβn0 hβn80).2).trans (by rw [hNk1]; exact hlamR.1)
      rw [hβeq]; exact (nstarRing_spec _ Cn Kc βnext _ hβn0 hβn80 hCn0 hNS).2
  have hGsmall : ∀ j, 1 ≤ j → j ≤ k + 1 →
      T'.pl.N j ^ (-2 + 2 * (T'.pl.P j).β) * T'.gaugeL Cn j ≤
        T'.pl.N j ^ (-2 + 9 * (T'.pl.P j).β / 4) ∧
      T'.pl.N j ^ (-2 + 9 * (T'.pl.P j).β / 4) ≤ 1 := by
    intro j hj hjk
    have hA := hAbsCn j hj hjk
    have h1 := hA.abs5R_drift.1
    have hP : T'.gaugeL Cn j = Tower.gaugeP (Cn (T'.pl.P j).β) (T'.pl.N j) := by
      unfold TowerData.gaugeL Layer.LayerParams.gauge Tower.gaugeP; rw [hNPj j hj]
    have hN1j : 1 ≤ T'.pl.N j := by
      have h4 := hlogN4' j hj hjk
      by_contra h
      push Not at h
      have := Real.log_nonpos (hposN j hj).le h.le
      linarith
    exact ⟨by rw [hP]; exact h1,
        Real.rpow_le_one_of_one_le_of_nonpos hN1j (by linarith [(T'.pl.P j).β_le])⟩
  have hGpos : ∀ (G : ℝ → ℝ) j, 1 ≤ j → j ≤ k + 1 → 0 ≤ T'.gaugeL G j := by
    intro G j hj hjk
    rw [pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T' G j (by omega)]
    exact Real.rpow_nonneg (by linarith [hlogN4' j hj hjk]) _
  have hball : ∀ m, 1 ≤ m → m ≤ k + 1 →
      T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m ≤
        2 * T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β) := by
    intro m hm hmk
    have h := (hGsmall m hm hmk).1
    have e : (-2 + 9 * (T'.pl.P m).β / 4) = (-2 + 9 / 4 * (T'.pl.P m).β) := by ring
    rw [e] at h
    have h0 : 0 ≤ T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β) := Real.rpow_nonneg (hposN m hm).le _
    change T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) * T'.gaugeL Cn m ≤ _
    linarith
  set VS : ℕ → ℝ := fun j ↦ CshRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ *
    Real.log (T'.pl.P j).N ^ CshRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ *
      T'.pl.sigmaFlat j *
      (T'.pl.P j).N ^ (-2 + 11 / 4 * (T'.pl.P j).β) with hVS
  set VB : ℝ := 3.3 * Real.sqrt (κc * T'.pl.base.A0) *
      (T'.pl.N 1 ^ (-4 + 4 * T'.betaL 1) * T'.gaugeL Cn 1 ^ 3) +
    (4 * T'.gaugeL Cr 1 ^ 2 + 2) * (2 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1) with hVB
  set Vn : ℝ := VB + ∑ i ∈ Finset.Ico 1 (k + 1), VS i +
    4 * T'.gaugeL Cr (k + 1) ^ 2 *
      (T'.pl.N (k + 1) ^ (-2 + 2 * T'.betaL (k + 1)) * T'.gaugeL Cn (k + 1)) with hVn
  clear_value VS VB Vn
  have hVnb : ∀ u ∈ Icc (T.pl.t k) t₁, ‖T'.Vlt (k + 1) u (T'.nodeRel (k + 1) u)‖ ≤ Vn := by
    intro u hu
    have hu0 : u ∈ Icc 0 t₁ := ⟨ht0.trans hu.1, hu.2⟩
    have hsite0 : T'.vStS u 0 = 0 := by
      obtain ⟨hηc, hstF⟩ := hsteering
      have hxc : ‖T'.xc u‖ ≤ g.r₀ / 2 := by have := hreg.siteOK u hu0; linarith [g.R₀_le, g.r₀_pos]
      unfold TowerData.vStS; rw [add_zero, (hstF u hu0).1]
      exact (ReducedSystem.vSt_eq_rotation_near_node g η hηc T'.xc T'.pl.ψ u hxc).2.1
    have hOm0 : |T'.pl.Om0 u| ≤ 3.3 * Real.sqrt (κc * T'.pl.base.A0) :=
      pdeR_row4_interval_form_s_cyl_6_aux_Om0 Cn T T' k hk hag.pl hSR
        (fun s hs ↦ (hcar s hs).1.1) u hu
    have hsv : ∀ i, 1 ≤ i → i ≤ k → ‖T'.pl.uL i u 0‖ ≤ VS i := by
      intro i hi hik
      have htIi : T'.pl.tIn i ≤ u := (htin i (by omega)).trans hu.1
      have hti : T'.pl.t i ≤ u := by rw [(hsc i hik).1]; exact (hleT i k hik le_rfl).trans hu.1
      have hd : ‖T'.nodeRel i u‖ ≤ (T'.pl.P i).N ^ (-2 + 9 / 4 * (T'.pl.P i).β) := by
        have h := ((hcar u hu).2.1 i hi hik).dist u ⟨htIi, le_rfl⟩
        have h2 := (hGsmall i hi (by omega)).1
        have e : (-2 + 9 * (T'.pl.P i).β / 4) = (-2 + 9 / 4 * (T'.pl.P i).β) := by ring
        rw [e, hNPj i hi] at h2
        have hβL : T'.betaL i = (T'.pl.P i).β := rfl
        rw [hβL, hNPj i hi] at h
        exact h.trans h2
      have hh := mu_L1_small_parked_ring_aux_siteVel K hK χ₀ hχ Cr T' i u u
          ((hrecs u hu).2.1 i hi hik) ⟨htIi, le_rfl⟩ hti hd
      simpa only [hVS] using hh
    have hsv0 : ‖T'.pl.uL 0 u 0‖ ≤ VB := by
      have hLn0 : T'.Lnode0 Cn 0 u := (hcar u hu).2.2.2.2.1
      have hu0u : u ∈ Icc (0 : ℝ) u := ⟨hu0.1, le_rfl⟩
      have hvel := hLn0.vel u hu0u
      have hdd := hLn0.dist u hu0u
      set d : R2 := T'.nodeRel 0 u with hd
      have hN1p := hposN 1 le_rfl
      have hXE_le : T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 ≤
          T'.pl.N 1 ^ (-2 + 9 / 4 * (T'.pl.P 1).β) := by
        have h := (hGsmall 1 le_rfl (by omega)).1
        have e : (-2 + 9 * (T'.pl.P 1).β / 4) = (-2 + 9 / 4 * (T'.pl.P 1).β) := by ring
        rw [e] at h; exact h
      have hdball : ‖d‖ ≤ 2 * T'.pl.N 1 ^ (-2 + 9 / 4 * (T'.pl.P 1).β) := hdd.trans (by linarith)
      have hN5 : (5 : ℝ) ≤ T'.pl.N 1 := by
        have h4 : (4 : ℝ) ≤ Real.log (T'.pl.N 1) := hlogN4' 1 le_rfl (by omega)
        have h5 : Real.exp 4 ≤ T'.pl.N 1 := by rw [← Real.le_log_iff_exp_le hN1p]; exact h4
        linarith [Real.add_one_le_exp (4 : ℝ)]
      have hNinv : T'.pl.N 1 ^ (-2 + 9 / 4 * (T'.pl.P 1).β) ≤ 1 / 5 := by
        have h1 : T'.pl.N 1 ^ (-2 + 9 / 4 * (T'.pl.P 1).β) ≤ T'.pl.N 1 ^ (-(1 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [(T'.pl.P 1).β_le])
        rw [Real.rpow_neg hN1p.le, Real.rpow_one] at h1
        have h2 : (T'.pl.N 1)⁻¹ ≤ (5 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hN5
        linarith [show (5 : ℝ)⁻¹ = 1 / 5 by norm_num]
      have hdR : ‖d‖ ≤ g.R₀ / 2 := by linarith [g.one_le_R₀]
      have hvStd : ‖T'.vStS u d‖ ≤ 2 * ‖d‖ := by
        obtain ⟨hηc, hstF⟩ := hsteering
        have hxc8 : ‖T'.xc u‖ ≤ g.R₀ / 2 := hreg.siteOK u hu0
        have hxc2 : ‖T'.xc u‖ ≤ g.r₀ / 2 := by linarith [g.R₀_le, g.r₀_pos]
        have hform := (ReducedSystem.vSt_eq_rotation_near_node g η hηc T'.xc T'.pl.ψ u hxc2).1 d hdR
        have hx1 : |T'.xc u 1| ≤ g.r₀ / 8 := by
          have := PiLp.norm_apply_le (T'.xc u) 1; rw [Real.norm_eq_abs] at this; linarith [g.R₀_le]
        have hd1 : |d 1| ≤ g.r₀ / 8 := by
          have := PiLp.norm_apply_le d 1; rw [Real.norm_eq_abs] at this; linarith [g.R₀_le]
        have hr0 := g.r₀_pos
        have hrc : g.rc T'.xc u = g.r₀ + T'.xc u 1 := rfl
        have hx1l := (abs_le.1 hx1).1
        have hd1l := (abs_le.1 hd1).1
        have hden : 0 < g.r₀ + T'.xc u 1 + d 1 := by linarith
        have hnum : 0 ≤ g.r₀ + T'.xc u 1 := by linarith
        have hrat : (g.r₀ + T'.xc u 1) / (g.r₀ + T'.xc u 1 + d 1) ≤ 2 := by
          rw [div_le_iff₀ hden]; linarith
        have hrat0 : 0 ≤ (g.r₀ + T'.xc u 1) / (g.r₀ + T'.xc u 1 + d 1) := div_nonneg hnum hden.le
        have hψ1' : |deriv T'.pl.ψ u| ≤ 1 := hψ1 u hu0
        have hcoef : |deriv T'.pl.ψ u * ((g.r₀ + T'.xc u 1) / (g.r₀ + T'.xc u 1 + d 1))| ≤ 2 := by
          rw [abs_mul, abs_of_nonneg hrat0]
          calc |deriv T'.pl.ψ u| * ((g.r₀ + T'.xc u 1) / (g.r₀ + T'.xc u 1 + d 1))
              ≤ 1 * ((g.r₀ + T'.xc u 1) / (g.r₀ + T'.xc u 1 + d 1)) :=
                mul_le_mul_of_nonneg_right hψ1' hrat0
            _ ≤ 2 := by linarith
        have hvS :
            T'.vStS u d = (deriv T'.pl.ψ u * ((g.r₀ + T'.xc u 1) / (g.r₀ + T'.xc u 1 + d 1))) •
            Frame.rotJ d := by
          change T'.vSt u (T'.xc u + d) = _
          rw [(hstF u hu0).1, hform, hrc]
        rw [hvS, norm_smul, ReducedSystem.norm_rotJ, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
      have hball0 : (0 : R2) ∈ Metric.closedBall (0 : R2)
          (2 * T'.pl.N 1 ^ (-2 + 9 / 4 * (T'.pl.P 1).β)) :=
        Metric.mem_closedBall_self
          (by have := Real.rpow_nonneg hN1p.le (-2 + 9 / 4 * (T'.pl.P 1).β); linarith)
      have hballd : d ∈ Metric.closedBall (0 : R2)
          (2 * T'.pl.N 1 ^ (-2 + 9 / 4 * (T'.pl.P 1).β)) := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hdball
      have hC1 : ∀ x ∈ Metric.closedBall (0 : R2) (2 * T'.pl.N 1 ^ (-2 + 9 / 4 * (T'.pl.P 1).β)),
          DifferentiableAt ℝ (T'.Vlt 1 u) x ∧ ‖fderiv ℝ (T'.Vlt 1 u) x‖ ≤ 4 * T'.gaugeL Cr 1 ^ 2 :=
            fun x hx ↦ by
        have h := hC2 1 le_rfl (by omega) (fun h ↦ absurd h (by omega)) u
            ⟨(htin 1 (by omega)).trans hu.1, hu.2⟩ x hx
        exact ⟨h.1, h.2.2.1⟩
      have hmv : ‖T'.Vlt 1 u d - T'.Vlt 1 u 0‖ ≤ 4 * T'.gaugeL Cr 1 ^ 2 * ‖d - 0‖ :=
        (convex_closedBall (0 : R2) _).norm_image_sub_le_of_norm_fderiv_le (fun x hx ↦ (hC1 x hx).1)
          (fun x hx ↦ (hC1 x hx).2)
          hball0 hballd
      rw [sub_zero] at hmv
      have hV0 : T'.Vlt 1 u 0 = T'.pl.uL 0 u 0 := by
        unfold TowerData.Vlt; rw [Finset.sum_range_one, hsite0, zero_add]
      have hVd : T'.Vlt 1 u d = T'.vStS u d + T'.pl.uL 0 u d := by
        unfold TowerData.Vlt; rw [Finset.sum_range_one]
      have hvn : T'.vNode 0 u = T'.pl.uL 0 u d := by rw [hd]; rfl
      have hY0 : 0 ≤ T'.pl.N 1 ^ (-4 + 4 * T'.betaL 1) * T'.gaugeL Cn 1 ^ 3 :=
        mul_nonneg (Real.rpow_nonneg hN1p.le _) (pow_nonneg (hGpos Cn 1 le_rfl (by omega)) 3)
      have hvel' : ‖T'.pl.uL 0 u d‖ ≤
          3.3 * Real.sqrt (κc * T'.pl.base.A0) *
          (T'.pl.N 1 ^ (-4 + 4 * T'.betaL 1) * T'.gaugeL Cn 1 ^ 3) := by
        rw [← hvn]; exact hvel.trans (mul_le_mul_of_nonneg_right hOm0 hY0)
      have hG2 : 0 ≤ 4 * T'.gaugeL Cr 1 ^ 2 + 2 := by positivity
      have htri : ‖T'.Vlt 1 u 0‖ ≤ ‖T'.Vlt 1 u d‖ + ‖T'.Vlt 1 u d - T'.Vlt 1 u 0‖ := by
        have := norm_sub_le (T'.Vlt 1 u d) (T'.Vlt 1 u d - T'.Vlt 1 u 0)
        rwa [sub_sub_cancel] at this
      calc ‖T'.pl.uL 0 u 0‖ = ‖T'.Vlt 1 u 0‖ := by rw [hV0]
        _ ≤ ‖T'.Vlt 1 u d‖ + ‖T'.Vlt 1 u d - T'.Vlt 1 u 0‖ := htri
        _ ≤ (‖T'.vStS u d‖ + ‖T'.pl.uL 0 u d‖) + 4 * T'.gaugeL Cr 1 ^ 2 * ‖d‖ := by
            have hn : ‖T'.Vlt 1 u d‖ ≤ ‖T'.vStS u d‖ + ‖T'.pl.uL 0 u d‖ := by
              rw [hVd]; exact norm_add_le _ _
            exact add_le_add hn hmv
        _ ≤ (2 * ‖d‖ + 3.3 * Real.sqrt (κc * T'.pl.base.A0) *
            (T'.pl.N 1 ^ (-4 + 4 * T'.betaL 1) * T'.gaugeL Cn 1 ^ 3)) +
              4 * T'.gaugeL Cr 1 ^ 2 * ‖d‖ := by gcongr
        _ = 3.3 * Real.sqrt (κc * T'.pl.base.A0) *
            (T'.pl.N 1 ^ (-4 + 4 * T'.betaL 1) * T'.gaugeL Cn 1 ^ 3) +
              (4 * T'.gaugeL Cr 1 ^ 2 + 2) * ‖d‖ := by ring
        _ ≤ VB := by rw [hVB]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hdd hG2)
    have hVlt0 : ‖T'.Vlt (k + 1) u 0‖ ≤ VB + ∑ i ∈ Finset.Ico 1 (k + 1), VS i := by
      refine (nbg_mu_sharp_ring_aux_Vlt_site T' (k + 1) u hsite0).2.trans ?_
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (show 0 < k + 1 by omega)]
      have h1 : ∑ i ∈ Finset.Ico (0 + 1) (k + 1), ‖T'.pl.uL i u 0‖ ≤
          ∑ i ∈ Finset.Ico 1 (k + 1), VS i :=
        Finset.sum_le_sum fun i hi ↦ by have h := Finset.mem_Ico.1 hi; exact hsv i h.1 (by omega)
      linarith
    set nR : R2 := T'.nodeRel (k + 1) u
    have hnRd : ‖nR‖ ≤ T'.pl.N (k + 1) ^ (-2 + 2 * T'.betaL (k + 1)) * T'.gaugeL Cn (k + 1) :=
      (hcar t₁ ⟨htk.le, le_rfl⟩).2.2.1 u ⟨by rw [htIn]; exact hu.1, hu.2⟩
    have hballR : nR ∈ Metric.closedBall (0 : R2)
        (2 * T'.pl.N (k + 1) ^ (-2 + 9 / 4 * (T'.pl.P (k + 1)).β)) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hnRd.trans (hball (k + 1) (by omega) le_rfl)
    have hball0' : (0 : R2) ∈ Metric.closedBall (0 : R2)
        (2 * T'.pl.N (k + 1) ^ (-2 + 9 / 4 * (T'.pl.P (k + 1)).β)) :=
      Metric.mem_closedBall_self
        (by have := Real.rpow_nonneg (hposN (k + 1) (by omega)).le
             (-2 + 9 / 4 * (T'.pl.P (k + 1)).β); linarith)
    have hC1k :
        ∀ x ∈ Metric.closedBall (0 : R2) (2 * T'.pl.N (k + 1) ^ (-2 + 9 / 4 * (T'.pl.P (k + 1)).β)),
        DifferentiableAt ℝ (T'.Vlt (k + 1) u) x ∧ ‖fderiv ℝ (T'.Vlt (k + 1) u) x‖ ≤
          4 * T'.gaugeL Cr (k + 1) ^ 2 := fun x hx ↦ by
      have h := hC2 (k + 1) (by omega) le_rfl (fun _ ↦ htk) u ⟨by rw [htIn]; exact hu.1, hu.2⟩ x hx
      exact ⟨h.1, h.2.2.1⟩
    have hmvk : ‖T'.Vlt (k + 1) u nR - T'.Vlt (k + 1) u 0‖ ≤
        4 * T'.gaugeL Cr (k + 1) ^ 2 * ‖nR - 0‖ :=
      (convex_closedBall (0 : R2) _).norm_image_sub_le_of_norm_fderiv_le (fun x hx ↦ (hC1k x hx).1)
        (fun x hx ↦ (hC1k x hx).2)
        hball0' hballR
    rw [sub_zero] at hmvk
    have htri : ‖T'.Vlt (k + 1) u nR‖ ≤ ‖T'.Vlt (k + 1) u 0‖ + ‖T'.Vlt (k + 1) u nR -
        T'.Vlt (k + 1) u 0‖ := by
      have := norm_add_le (T'.Vlt (k + 1) u 0) (T'.Vlt (k + 1) u nR - T'.Vlt (k + 1) u 0)
      rwa [add_sub_cancel] at this
    have hG4 : 0 ≤ 4 * T'.gaugeL Cr (k + 1) ^ 2 := by positivity
    calc ‖T'.Vlt (k + 1) u nR‖ ≤ ‖T'.Vlt (k + 1) u 0‖ + ‖T'.Vlt (k + 1) u nR -
          T'.Vlt (k + 1) u 0‖ := htri
      _ ≤ (VB + ∑ i ∈ Finset.Ico 1 (k + 1), VS i) + 4 * T'.gaugeL Cr (k + 1) ^ 2 * ‖nR‖ :=
        add_le_add hVlt0 hmvk
      _ ≤ Vn := by rw [hVn]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hnRd hG4)
  have hthrμ : Vn * 2 / (g.r₀ / 2) ≤ 1e-7 := by
    have hσeq : ∀ j, j ≤ k → T'.pl.sigmaFlat j = T.pl.sigmaFlat j :=
      fun j hj ↦ (hsc j hj).2.2.2.2.2.2.2.1
    have hL4 : ∀ j, 1 ≤ j → j ≤ k + 1 → 4 ≤ Real.log (T'.pl.N j) := hlogN4'
    have hLpos : ∀ j, 1 ≤ j → j ≤ k + 1 → 0 < Real.log (T'.pl.N j) := fun j hj hjk ↦ by
      linarith [hL4 j hj hjk]
    have hLge : ∀ j, 1 ≤ j → j ≤ k + 1 → Real.log (T'.pl.N 1) ≤ Real.log (T'.pl.N j) := by
      intro j hj hjk
      induction j with
      | zero => omega
      | succ m ih =>
        rcases Nat.eq_zero_or_pos m with h0 | hm
        · subst h0; exact le_rfl
        · have h1 := ih hm (by omega)
          have h2 := hlog2 m hm (by omega)
          linarith [hL4 m hm (by omega)]
    have hVSj : ∀ j, 1 ≤ j → j ≤ k → VS j ≤ 3e-17 / Real.log (T'.pl.N j) := by
      intro j hj hjk
      obtain ⟨ha, -, -⟩ := hμthrR T' j hj (hNst j hj (by omega))
      have hLj := hL4 j hj (by omega)
      have hLp := hLpos j hj (by omega)
      have hL6pos : 0 < Real.log (T'.pl.N j) ^ 6 := by positivity
      have hNγ0 : 0 ≤ T'.pl.N j ^ (3 / 4 * (T'.pl.P j).β) := Real.rpow_nonneg (hposN j hj).le _
      set A := CshRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ *
          Real.log (T'.pl.P j).N ^ CshRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ *
        (T'.pl.P j).N ^ (-2 + 11 / 4 * (T'.pl.P j).β) with hA
      have hVSA : VS j = A * T'.pl.sigmaFlat j := by simp only [hVS, hA]; ring
      have hs0 : 0 ≤ T'.pl.sigmaFlat j := Real.sqrt_nonneg _
      have hrhs : 0 ≤ 3e-17 / Real.log (T'.pl.N j) := by positivity
      rcases le_or_gt A 0 with hAneg | hApos
      · rw [hVSA]; exact (mul_nonpos_iff.2 (Or.inr ⟨hAneg, hs0⟩)).trans hrhs
      · have h1 : A * T'.pl.N j ^ (3 / 4 * (T'.pl.P j).β) ≤ 1e-12 / Real.log (T'.pl.N j) ^ 6 := by
          rw [le_div_iff₀ hL6pos]
          have e : A * T'.pl.N j ^ (3 / 4 * (T'.pl.P j).β) * Real.log (T'.pl.N j) ^ 6 =
              Real.log (T'.pl.N j) ^ 6 * T'.pl.N j ^ (3 / 4 * (T'.pl.P j).β) * A := by ring
          rw [e]; exact ha
        have hstep := hfam_of_Lr_aux_sigmaStep K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext
            hD hlogN4 j hj hjk
        have hprev := hfam_of_Lr_aux_sigmaPrev K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k
            βnext hD j hj hjk
        rw [← hNj j hjk, ← hPj j hjk, ← hσeq j hjk, ← hσeq (j - 1) (by omega)] at hstep
        rw [← hNj j hjk, ← hσeq (j - 1) (by omega)] at hprev
        have h2 : VS j ≤ 19.1 * T'.pl.sigmaFlat (j - 1) *
            (A * T'.pl.N j ^ (3 / 4 * (T'.pl.P j).β)) := by
          rw [hVSA]
          have := mul_le_mul_of_nonneg_left hstep hApos.le
          calc A * T'.pl.sigmaFlat j ≤
                A * (19.1 * T'.pl.N j ^ (3 / 4 * (T'.pl.P j).β) * T'.pl.sigmaFlat (j - 1)) := this
            _ = 19.1 * T'.pl.sigmaFlat (j - 1) *
                (A * T'.pl.N j ^ (3 / 4 * (T'.pl.P j).β)) := by ring
        have h3 : 19.1 * T'.pl.sigmaFlat (j - 1) * (A * T'.pl.N j ^ (3 / 4 * (T'.pl.P j).β)) ≤
            19.1 * (Real.log (T'.pl.N j) ^ 4 / 160000) * (1e-12 / Real.log (T'.pl.N j) ^ 6) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hprev (by norm_num)) h1 (mul_nonneg hApos.le hNγ0)
            (by positivity)
        have h4 : 19.1 * (Real.log (T'.pl.N j) ^ 4 / 160000) * (1e-12 / Real.log (T'.pl.N j) ^ 6) ≤
            3e-17 / Real.log (T'.pl.N j) := by
          have e : 19.1 * (Real.log (T'.pl.N j) ^ 4 / 160000) * (1e-12 / Real.log (T'.pl.N j) ^ 6) =
              (19.1 * 1e-12 / 160000) / Real.log (T'.pl.N j) ^ 2 := by
            field_simp
          rw [e, div_le_div_iff₀ (by positivity) hLp]
          nlinarith
        linarith
    have hsum : ∀ n, 1 ≤ n → n ≤ k →
        ∑ j ∈ Finset.Ico 1 (n + 1), VS j ≤
          3e-17 * (2 / Real.log (T'.pl.N 1) - 1 / Real.log (T'.pl.N n)) := by
      intro n hn hnk
      induction n with
      | zero => omega
      | succ m ih =>
        rcases Nat.eq_zero_or_pos m with h0 | hm
        · subst h0
          rw [show (0 + 1 + 1 : ℕ) = 2 from rfl, show Finset.Ico 1 2 = {1} from rfl,
              Finset.sum_singleton]
          have h1 := hVSj 1 le_rfl hk
          have e : 3e-17 * (2 / Real.log (T'.pl.N 1) - 1 / Real.log (T'.pl.N (0 + 1))) =
              3e-17 / Real.log (T'.pl.N 1) := by
            ring
          rw [e]; exact h1
        · rw [Finset.sum_Ico_succ_top (show 1 ≤ m + 1 by omega)]
          have h1 := ih hm (by omega)
          have h2 := hVSj (m + 1) (by omega) hnk
          have hLm := hLpos m hm (by omega)
          have hLm1p := hLpos (m + 1) (by omega) (by omega)
          have hLm1 : 2 * Real.log (T'.pl.N m) ≤ Real.log (T'.pl.N (m + 1)) := hlog2 m hm (by omega)
          have hinv : 1 / Real.log (T'.pl.N (m + 1)) ≤ 1 / (2 * Real.log (T'.pl.N m)) :=
            one_div_le_one_div_of_le (by positivity) hLm1
          have e2 : 1 / (2 * Real.log (T'.pl.N m)) = (1 / Real.log (T'.pl.N m)) / 2 := by ring
          have e3 : 3e-17 / Real.log (T'.pl.N (m + 1)) =
              3e-17 * (1 / Real.log (T'.pl.N (m + 1))) := by ring
          rw [e2] at hinv
          rw [e3] at h2
          nlinarith
    have hSumVS : ∑ j ∈ Finset.Ico 1 (k + 1), VS j ≤ 6e-17 / Real.log (T'.pl.N 1) := by
      have h := hsum k hk le_rfl
      have h0 : 0 ≤ 1 / Real.log (T'.pl.N k) := by have := hLpos k hk (by omega); positivity
      have e : 6e-17 / Real.log (T'.pl.N 1) = 3e-17 * (2 / Real.log (T'.pl.N 1)) := by ring
      rw [e]; nlinarith
    have hW : ∀ j, 1 ≤ j → j ≤ k + 1 → ∀ X : ℝ, 0 ≤ X →
        Real.log (T'.pl.N j) ^ 6 * T'.pl.N j ^ (3 / 4 * (T'.pl.P j).β) * X ≤ 1e-12 →
        X ≤ 1e-12 / Real.log (T'.pl.N j) ^ 6 := by
      intro j hj hjk X hX h
      have hL6 : 0 < Real.log (T'.pl.N j) ^ 6 := by have := hLpos j hj hjk; positivity
      have hN1j : 1 ≤ T'.pl.N j := by
        have h4 := hL4 j hj hjk
        by_contra hc
        push Not at hc
        have := Real.log_nonpos (hposN j hj).le hc.le
        linarith
      have hNγ : 1 ≤ T'.pl.N j ^ (3 / 4 * (T'.pl.P j).β) :=
        Real.one_le_rpow hN1j (by linarith [(T'.pl.P j).β_pos])
      rw [le_div_iff₀ hL6]
      have h1 : X * Real.log (T'.pl.N j) ^ 6 * 1 ≤ X * Real.log (T'.pl.N j) ^ 6 * T'.pl.N j ^
          (3 / 4 * (T'.pl.P j).β) :=
        mul_le_mul_of_nonneg_left hNγ (mul_nonneg hX hL6.le)
      have e : Real.log (T'.pl.N j) ^ 6 * T'.pl.N j ^ (3 / 4 * (T'.pl.P j).β) * X =
          X * Real.log (T'.pl.N j) ^ 6 * T'.pl.N j ^ (3 / 4 * (T'.pl.P j).β) := by ring
      rw [mul_one] at h1
      linarith
    obtain ⟨-, hb1, hc1⟩ := hμthrR T' 1 le_rfl (hNst 1 le_rfl (by omega))
    obtain ⟨-, hbk, -⟩ := hμthrR T' (k + 1) (by omega) (hNst (k + 1) (by omega) le_rfl)
    have hX1 : 0 ≤ T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 :=
      mul_nonneg (Real.rpow_nonneg (hposN 1 le_rfl).le _) (hGpos Cn 1 le_rfl (by omega))
    have hXk : 0 ≤ T'.pl.N (k + 1) ^ (-2 + 2 * T'.betaL (k + 1)) * T'.gaugeL Cn (k + 1) :=
      mul_nonneg (Real.rpow_nonneg (hposN (k + 1) (by omega)).le _)
        (hGpos Cn (k + 1) (by omega) le_rfl)
    have hGr1 := hGpos Cr 1 le_rfl (by omega)
    have hGn1 := hGpos Cn 1 le_rfl (by omega)
    have hGrk := hGpos Cr (k + 1) (by omega) le_rfl
    have hGnk := hGpos Cn (k + 1) (by omega) le_rfl
    have hB1 : 0 ≤ T'.gaugeL Cr 1 ^ 4 + 4 * T'.gaugeL Cr 1 ^ 2 + T'.gaugeL Cn 1 + 2 := by positivity
    have hBk : 0 ≤ T'.gaugeL Cr (k + 1) ^ 4 + 4 * T'.gaugeL Cr (k + 1) ^ 2 +
        T'.gaugeL Cn (k + 1) + 2 := by
      positivity
    have hb1' := hW 1 le_rfl (by omega)
      ((T'.gaugeL Cr 1 ^ 4 + 4 * T'.gaugeL Cr 1 ^ 2 + T'.gaugeL Cn 1 + 2) *
        (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1))
      (mul_nonneg hB1 hX1) hb1
    have hc1' := hW 1 le_rfl (by omega) (T'.pl.N 1 ^ (-4 + 4 * T'.betaL 1) * T'.gaugeL Cn 1 ^ 3)
      (mul_nonneg (Real.rpow_nonneg (hposN 1 le_rfl).le _) (pow_nonneg hGn1 3)) hc1
    have hbk' := hW (k + 1) (by omega) le_rfl
      ((T'.gaugeL Cr (k + 1) ^ 4 + 4 * T'.gaugeL Cr (k + 1) ^ 2 + T'.gaugeL Cn (k + 1) + 2) *
        (T'.pl.N (k + 1) ^ (-2 + 2 * T'.betaL (k + 1)) * T'.gaugeL Cn (k + 1)))
      (mul_nonneg hBk hXk) hbk
    have hκA0 : Real.sqrt (κc * T'.pl.base.A0) ≤ 317 := by
      have e : κc * T'.pl.base.A0 = 1e5 := by
        rw [hbase]; exact hD.base.normalisation
      rw [e, Real.sqrt_le_left (by norm_num)]; norm_num
    have hVB : VB ≤ 1049e-12 / Real.log (T'.pl.N 1) ^ 6 := by
      have h1 : (4 * T'.gaugeL Cr 1 ^ 2 + 2) *
          (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1) ≤
          (T'.gaugeL Cr 1 ^ 4 + 4 * T'.gaugeL Cr 1 ^ 2 + T'.gaugeL Cn 1 + 2) *
            (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1) :=
        mul_le_mul_of_nonneg_right (by have := pow_nonneg hGr1 4; linarith [hGn1]) hX1
      have hc0 : 0 ≤ T'.pl.N 1 ^ (-4 + 4 * T'.betaL 1) * T'.gaugeL Cn 1 ^ 3 :=
        mul_nonneg (Real.rpow_nonneg (hposN 1 le_rfl).le _) (pow_nonneg hGn1 3)
      have h2 : 3.3 * Real.sqrt (κc * T'.pl.base.A0) *
          (T'.pl.N 1 ^ (-4 + 4 * T'.betaL 1) * T'.gaugeL Cn 1 ^ 3) ≤
          3.3 * 317 * (1e-12 / Real.log (T'.pl.N 1) ^ 6) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hκA0 (by norm_num)) hc1' hc0 (by positivity)
      have e : VB = 3.3 * Real.sqrt (κc * T'.pl.base.A0) *
          (T'.pl.N 1 ^ (-4 + 4 * T'.betaL 1) * T'.gaugeL Cn 1 ^ 3) +
          2 * ((4 * T'.gaugeL Cr 1 ^ 2 + 2) *
            (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1)) := by rw [hVB]; ring
      rw [e]
      have hL6 : 0 < Real.log (T'.pl.N 1) ^ 6 := by have := hLpos 1 le_rfl (by omega); positivity
      have : 3.3 * 317 * (1e-12 / Real.log (T'.pl.N 1) ^ 6) +
          2 * (1e-12 / Real.log (T'.pl.N 1) ^ 6) ≤ 1049e-12 / Real.log (T'.pl.N 1) ^ 6 := by
        have e2 : 3.3 * 317 * (1e-12 / Real.log (T'.pl.N 1) ^ 6) +
            2 * (1e-12 / Real.log (T'.pl.N 1) ^ 6) =
            (3.3 * 317 + 2) * 1e-12 / Real.log (T'.pl.N 1) ^ 6 := by ring
        rw [e2]; exact div_le_div_of_nonneg_right (by norm_num) hL6.le
      linarith [h1.trans hb1']
    have hchild : 4 * T'.gaugeL Cr (k + 1) ^ 2 *
        (T'.pl.N (k + 1) ^ (-2 + 2 * T'.betaL (k + 1)) * T'.gaugeL Cn (k + 1)) ≤
        1e-12 / Real.log (T'.pl.N (k + 1)) ^ 6 := by
      have h1 : 4 * T'.gaugeL Cr (k + 1) ^ 2 *
          (T'.pl.N (k + 1) ^ (-2 + 2 * T'.betaL (k + 1)) * T'.gaugeL Cn (k + 1)) ≤
          (T'.gaugeL Cr (k + 1) ^ 4 + 4 * T'.gaugeL Cr (k + 1) ^ 2 + T'.gaugeL Cn (k + 1) + 2) *
            (T'.pl.N (k + 1) ^ (-2 + 2 * T'.betaL (k + 1)) * T'.gaugeL Cn (k + 1)) :=
        mul_le_mul_of_nonneg_right (by have := pow_nonneg hGrk 4; linarith [hGnk]) hXk
      exact h1.trans hbk'
    have hr0 : g.r₀⁻¹ ≤ Real.log (T'.pl.N 1) := by rw [hN1]; exact hD.basesmall.2.2.2.2.1
    have hr0pos := g.r₀_pos
    have hL1 := hL4 1 le_rfl (by omega)
    have hL1p := hLpos 1 le_rfl (by omega)
    have hLk1 := hLge (k + 1) (by omega) le_rfl
    set L1 := Real.log (T'.pl.N 1)
    set Lk := Real.log (T'.pl.N (k + 1))
    have hVnle : Vn ≤ 1049e-12 / L1 ^ 6 + 6e-17 / L1 + 1e-12 / Lk ^ 6 := by
      rw [hVn]; linarith [hVB, hSumVS, hchild]
    have hVn0 : 0 ≤ Vn := by
      have := hVnb (T.pl.t k) ⟨le_rfl, htk.le⟩; exact (norm_nonneg _).trans this
    have e : Vn * 2 / (g.r₀ / 2) = 4 * Vn * g.r₀⁻¹ := by field_simp; ring
    rw [e]
    have h1 : 4 * Vn * g.r₀⁻¹ ≤ 4 * Vn * L1 := mul_le_mul_of_nonneg_left hr0 (by positivity)
    refine h1.trans ?_
    have hLkp : 0 < Lk := by linarith
    have hA : 1049e-12 / L1 ^ 6 * L1 ≤ 1049e-12 / 4 ^ 5 := by
      rw [div_mul_eq_mul_div, show L1 ^ 6 = L1 ^ 5 * L1 by ring, mul_div_mul_right _ _ hL1p.ne']
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (pow_le_pow_left₀ (by norm_num) hL1 5)
    have hB : 6e-17 / L1 * L1 = 6e-17 := div_mul_cancel₀ _ hL1p.ne'
    have hC : 1e-12 / Lk ^ 6 * L1 ≤ 1e-12 / 4 ^ 5 := by
      have h2 : 1e-12 / Lk ^ 6 * L1 ≤ 1e-12 / Lk ^ 6 * Lk :=
        mul_le_mul_of_nonneg_left hLk1 (by positivity)
      refine h2.trans ?_
      rw [div_mul_eq_mul_div, show Lk ^ 6 = Lk ^ 5 * Lk by ring, mul_div_mul_right _ _ hLkp.ne']
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (pow_le_pow_left₀ (by norm_num) (hL1.trans hLk1) 5)
    have hsum3 : 4 * Vn * L1 ≤ 4 * ((1049e-12 / L1 ^ 6 + 6e-17 / L1 + 1e-12 / Lk ^ 6) * L1) := by
      have := mul_le_mul_of_nonneg_right hVnle hL1p.le; linarith
    refine hsum3.trans ?_
    rw [add_mul, add_mul, hB]
    have h45 : (4 : ℝ) ^ 5 = 1024 := by norm_num
    rw [h45] at hA hC
    linarith
  exact mu_L1_small_along (hD := hD) (c := c) (T' := T') (t₁ := t₁) (hrun := hrun) (hreg := hreg)
      (hlen := hlen2)
    (Vn := Vn) (hVn := hVnb) (hthrμ := hthrμ)

/-- The background gradient `G` of the node background of layer `k + 1` and the planar gradient
`Glt` differ by at most `0.01 A_flat` along the run. -/
private theorem hfam_of_Lr_aux_EGc {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ)
    (Kc : ThrConsts)
    (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hNR : NodeRowsBound g κc Pr K hK χ₀ hχ η b Cr Cd En EnFloor NEn NCd Nrow)
    (hlogN4 : ∀ j, 1 ≤ j → j ≤ k → 4 ≤ Real.log (T.pl.N j))
    (hμthrR : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
      Real.log (T'.pl.N j) ^ 6 * T'.pl.N j ^ (3 / 4 * (T'.pl.P j).β) *
          (CshRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ *
              Real.log (T'.pl.P j).N ^ CshRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ *
            (T'.pl.P j).N ^ (-2 + 11 / 4 * (T'.pl.P j).β)) ≤ 1e-12 ∧
        Real.log (T'.pl.N j) ^ 6 * T'.pl.N j ^ (3 / 4 * (T'.pl.P j).β) *
          ((T'.gaugeL Cr j ^ 4 + 4 * T'.gaugeL Cr j ^ 2 + T'.gaugeL Cn j + 2) *
            (T'.pl.N j ^ (-2 + 2 * T'.betaL j) * T'.gaugeL Cn j)) ≤ 1e-12 ∧
        Real.log (T'.pl.N j) ^ 6 * T'.pl.N j ^ (3 / 4 * (T'.pl.P j).β) *
          (T'.pl.N j ^ (-4 + 4 * T'.betaL j) * T'.gaugeL Cn j ^ 3) ≤ 1e-12)
    (hCrCn : ∀ β : ℝ, Cr β ≤ Cn β)
    (aPrev' : ℝ) (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrev' t₁)
    (hB' : T'.BaseOKRing Cn b)
    (hreg : T'.RunRegular k t₁)
    (hlamR : (NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
      Real.log ((T'.pl.P (k + 1)).N) ∧
      T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
      Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
      T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β) ∧
      5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N)))
    (htk : T.pl.t k ≤ t₁)
    (hcar : ∀ s ∈ Icc (T.pl.t k) t₁, StageCarried Cn T T' k s)
    (hpre2 : ∀ s ∈ Icc (T.pl.t k) t₁, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k s ∧
      StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k s) :
    ∀ t ∈ Icc (T.pl.t k) t₁, ‖(T'.nbg (k + 1) t₁).G t - T'.pl.Glt (k + 1) t‖ ≤
      0.01 * T.pl.Aflat k := by
  have hSR := hD.state.1
  have hk : 1 ≤ k := hD.hk
  have hκ : 0 < κc := hD.kpos
  obtain ⟨hsc, -, -, _⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hrun.1.pl hSR.t_mono
  have hNj : ∀ j, j ≤ k → T'.pl.N j = T.pl.N j := fun j hj ↦ (hsc j hj).2.2.2.1
  have hβeq : (T'.pl.P (k + 1)).β = βnext := hrun.2.1
  have hNk1 : T'.pl.N (k + 1) = (T'.pl.P (k + 1)).N := by simp [Tower.TowerData.N]
  have hposN : ∀ j, 1 ≤ j → 0 < T'.pl.N j := fun j _ ↦
    TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl j
  have hNst : ∀ j, 1 ≤ j → j ≤ k + 1 → NStar (T'.pl.P j).β ≤ T'.pl.N j :=
    hD.nStar_le_N_succ hrun.1.pl hrun.2.1 hlamR.1
  have hlogN4' : ∀ j, 1 ≤ j → j ≤ k + 1 → 4 ≤ Real.log (T'.pl.N j) := by
    intro j hj1 hjk
    rcases Nat.lt_or_ge j (k + 1) with hlt | hge
    · rw [hNj j (by omega)]; exact hlogN4 j hj1 (by omega)
    · have hj : j = k + 1 := by omega
      rw [hj, hNk1]; linarith [hlamR.2.1, hlogN4 k hk le_rfl]
  have htIn : T'.pl.tIn (k + 1) = T.pl.t k := by
    change T'.pl.t (k + 1 - 1) = _
    rw [Nat.add_sub_cancel]; exact (hsc k le_rfl).1
  have ht0 : 0 ≤ T.pl.t k := sfR_book_aux_t_nonneg hSR k le_rfl
  have hμ := hμthrR T' (k + 1) (by omega) (hNst (k + 1) (by omega) le_rfl)
  obtain ⟨-, -, -, -, hrows', -, -, -, -, -, -⟩ := id hNR
  have hRA := rowAnteRing_child_along_run (hD := hD) (c := c) (T' := T') (t₁ := t₁)
      (hrun := hrun) (hB' := hB')
    (hcar := hcar) (hpre := hpre2) (hlam := hlamR) (hlogN4 := hlogN4')
  set X : ℝ := T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) * T'.gaugeL Cn (k + 1) with hX
  set P : ℝ := Real.log (T'.pl.N (k + 1)) ^ Cr (T'.pl.P (k + 1)).β with hP
  have hN1' : 1 ≤ T'.pl.N (k + 1) := by
    have h4 := hlogN4' (k + 1) (by omega) le_rfl
    by_contra h
    push Not at h
    have := Real.log_nonpos (hposN (k + 1) (by omega)).le h.le
    linarith
  have hL1 : 1 ≤ Real.log (T'.pl.N (k + 1)) := by linarith [hlogN4' (k + 1) (by omega) le_rfl]
  have hβn0 : 0 < (T'.pl.P (k + 1)).β := (T'.pl.P (k + 1)).β_pos
  have hβn80 : (T'.pl.P (k + 1)).β ≤ 1 / 80 := (T'.pl.P (k + 1)).β_le
  have hCr0 : 0 < Cr (T'.pl.P (k + 1)).β := by
    have h1 := hD.cg _ hβn0 hβn80; have : 0 < 8 / (T'.pl.P (k + 1)).β := by positivity
    linarith
  have hCn0 : 0 < Cn (T'.pl.P (k + 1)).β := lt_of_lt_of_le hCr0 (hCrCn _)
  have hGr : T'.gaugeL Cr (k + 1) = P := by
    rw [hP]; exact pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T' Cr (k + 1) (by omega)
  have hGn : T'.gaugeL Cn (k + 1) = Real.log (T'.pl.N (k + 1)) ^ Cn (T'.pl.P (k + 1)).β :=
    pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T' Cn (k + 1) (by omega)
  have hgL1 : 1 ≤ T'.gaugeL Cn (k + 1) := by rw [hGn]; exact Real.one_le_rpow hL1 hCn0.le
  have hX0 : 0 ≤ X := by
    rw [hX]; exact mul_nonneg (Real.rpow_nonneg (hposN (k + 1) (by omega)).le _) (by linarith)
  have hsmall : (1 + 4 * P ^ 4 + 8 * P ^ 4) * X ≤ 1e-3 ∧ 2 * X ≤ min 1 (g.R₀ / 8) := by
    obtain ⟨-, hb, -⟩ := hμ
    have hβL : T'.betaL (k + 1) = (T'.pl.P (k + 1)).β := rfl
    rw [hβL, hGr, ← hX] at hb
    have hL6 : (1 : ℝ) ≤ Real.log (T'.pl.N (k + 1)) ^ 6 := one_le_pow₀ hL1
    have hNβ : 1 ≤ T'.pl.N (k + 1) ^ (3 / 4 * (T'.pl.P (k + 1)).β) :=
      Real.one_le_rpow hN1' (by positivity)
    have hbr0 : 0 ≤ (P ^ 4 + 4 * P ^ 2 + T'.gaugeL Cn (k + 1) + 2) * X := by positivity
    have hw1 : 1 ≤ Real.log (T'.pl.N (k + 1)) ^ 6 * T'.pl.N (k + 1) ^
        (3 / 4 * (T'.pl.P (k + 1)).β) := one_le_mul_of_one_le_of_one_le hL6 hNβ
    have hbr : (P ^ 4 + 4 * P ^ 2 + T'.gaugeL Cn (k + 1) + 2) * X ≤ 1e-12 :=
      le_trans (le_mul_of_one_le_left hbr0 hw1) (by simpa [mul_assoc] using hb)
    have hP4 : 0 ≤ P ^ 4 := by positivity
    have hP2 : 0 ≤ P ^ 2 := by positivity
    constructor
    · have hle : 1 + 4 * P ^ 4 + 8 * P ^ 4 ≤
          12 * (P ^ 4 + 4 * P ^ 2 + T'.gaugeL Cn (k + 1) + 2) := by linarith
      have h1 := mul_le_mul_of_nonneg_right hle hX0
      have h2 : 12 * (P ^ 4 + 4 * P ^ 2 + T'.gaugeL Cn (k + 1) + 2) * X ≤ 12 * 1e-12 := by linarith
      linarith
    · have hle : (2 : ℝ) ≤ P ^ 4 + 4 * P ^ 2 + T'.gaugeL Cn (k + 1) + 2 := by linarith
      have h2 : 2 * X ≤ 1e-12 := (mul_le_mul_of_nonneg_right hle hX0).trans hbr
      exact h2.trans (le_min (by norm_num) (by linarith [g.one_le_R₀]))
  have hΓ := gamFlat_C21_of_rows (steer := fun (T₁ : TowerData g κc Pr) τ ↦ T₁.SteerAlongRun η τ)
      (Cr := Cr) (Cn := Cn) (Nrow := Nrow)
    (hrows := hrows') (T' := T') (k := k) (s := t₁) (hante := hRA) (hρ := hsmall.2)
  have hcore : ∀ u ∈ Icc (T.pl.t k) t₁, HasFDerivAt T'.GamBar (0 : R2 →L[ℝ] ℝ) (T'.xc u) :=
    fun u hu ↦
    chainR_burnin_aux_flat b T' hB'.GamBar_eq (T'.xc u) (hreg.siteOK u ⟨ht0.trans hu.1, hu.2⟩)
  have hA1 : 1 ≤ T.pl.Aflat k := by
    obtain ⟨hψpos, hψle, -, -⟩ :=
      (schedule_sizes_ring (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) T Cn k hD.state).1 k hk le_rfl
    have h32 := (sfR_adapt_aux_Aflat_k (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) hD.state).2.1
    have hNk : T.pl.N k = (T.pl.P k).N := by simp [Tower.TowerData.N, show k ≠ 0 by omega]
    have hNpos : 0 < (T.pl.P k).N := (T.pl.P k).N_pos
    have hN1k : 1 ≤ (T.pl.P k).N := by
      have h4 := hlogN4 k hk le_rfl
      rw [hNk] at h4
      by_contra h
      push Not at h
      have := Real.log_nonpos hNpos.le h.le
      linarith
    have hθN : 1 ≤ (T.pl.P k).thetaPark * T.pl.N k := by
      rw [hNk]; unfold LayerParams.thetaPark
      rw [← Real.rpow_add_one hNpos.ne']
      exact Real.one_le_rpow hN1k (by linarith [(T.pl.P k).β_pos])
    have hAf := hSR.Aflat_pos k le_rfl
    have h2 : T.pl.Aflat k * T.pl.psi0 k ≤ T.pl.Aflat k * 0.0069 :=
      mul_le_mul_of_nonneg_left hψle hAf.le
    linarith
  have hoff : ∀ u ∈ Icc (T.pl.t k) t₁, ‖T'.nodeRel (k + 1) u‖ ≤
      T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) * T'.gaugeL Cn (k + 1) :=
    fun u hu ↦ (hcar t₁ ⟨htk, le_rfl⟩).2.2.1 u ⟨by rw [htIn]; exact hu.1, hu.2⟩
  have hEGc := nbg_G_close_ring (hrun := hrun) (c := c) (T' := T') (s := t₁) (hoff := hoff)
    (G₀ := 4 * P ^ 4) (L := 8 * P ^ 4) (hG₀ := by positivity) (hL := by positivity)
    (hΓ0 := fun u hu ↦ hΓ.1 u ⟨by rw [htIn]; exact hu.1, hu.2⟩)
      (hΓ := fun u hu ↦ hΓ.2 u ⟨by rw [htIn]; exact hu.1, hu.2⟩)
    (hsmallG := hsmall.1) (hgL := hgL1) (hN1 := hN1') (hcore := hcore) (hA := hA1)
  exact hEGc

/-- Facts the stage family needs from a run inside the horizon: the gain stays below
`exp(LamHi - 9)`, every kinematic recipe of layer `k + 1` is in the phase regime with a constant
`C_X` at most the gauge, and the stretching integral `∫ |μ|` is at most `10⁻⁷`. -/
theorem hfam_of_Lr_aux_hR3 {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts)
    (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hNR : NodeRowsBound g κc Pr K hK χ₀ hχ η b Cr Cd En EnFloor NEn NCd Nrow)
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
    (hlogN4 : ∀ j, 1 ≤ j → j ≤ k → 4 ≤ Real.log (T.pl.N j))
    (Ct : ℝ → ℝ)
    (hCt : TaylorRowsRing g κc Pr K hK χ₀ hχ (fun T τ ↦ T.SteerAlongRun η τ) b Cr Ct Nrow)
    (hCgR : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 0 ≤ Ct β ∧ CgLowerR Ct β ≤ Cr β)
    :
    ∀ (aPrev' : ℝ) (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ),
      c.D ≤ (if k = 1 then rbD2 else rsD2) →
      κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ aPrev' →
      aPrev' ≤ κc * (Real.exp 0.123 * T.pl.Aflat k) →
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrev' t₁ →
      T'.BaseOKRing Cn b → T'.RunRegular k t₁ →
      t₁ ≤ T.pl.t k + (1.09 / T.pl.sigmaFlat (k - 1) +
        3.75 / (T.pl.steerSched (k + 1) *
          (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ))) →
      T.pl.t k < t₁ →
      (∀ s ∈ Icc (T.pl.t k) t₁, StageCarried Cn T T' k s) →
      (∀ u ∈ Icc (T.pl.t k) t₁, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
        StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
        Tower.StageH2 T'.pl k u) →
      (∀ u ∈ Icc (T.pl.t k) t₁, |T'.pl.growth (k + 1) u| ≤ Real.exp (T.LamHi k - 9)) ∧
      (∃ CX : ℝ, 0 < CX ∧ CX ≤ (T'.pl.P (k + 1)).gauge (Cr (T'.pl.P (k + 1)).β) ∧
        ∀ s ∈ Icc (T.pl.t k) t₁,
        ∀ R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) s),
          T'.IsKinOnRing (k + 1) s R →
          ∀ t ∈ Icc (T.pl.t k) s, Layer.PhaseRegimeRing g (R.X t) (T'.pl.P (k + 1)).M
            (T'.pl.P (k + 1)).gammaStar CX
            ((T'.pl.P (k + 1)).gammaStar * (T'.pl.P (k + 1)).ell)) ∧
      (∀ w ∈ Ioc (T.pl.t k) t₁, ∫ t in (T'.nbg (k + 1) w).tIn..(T'.nbg (k + 1) w).τ,
        |(T'.nbg (k + 1) w).mu t| ≤ 1e-7) := by
  obtain ⟨hCM, henf, -, hnondeg, habs14, hCrCn, -, -, hGb1, -, -, -, -, -, -, hthrκR, -, -, -,
      hthr4n, -, -, -, -, -, -, -, -, -, -, -, -,
    -, hμthrR⟩ := id hthr
  intro aPrev' c T' t₁ hcD hpaL hpaU hrun hB' hreg hlenS htk hcar hrecs
  have hSR := hD.state.1
  have hk : 1 ≤ k := hD.hk
  have hκ : 0 < κc := hD.kpos
  have hlamR := hlam aPrev' c T' t₁ hrun
  obtain ⟨hsc, -, -, hbase⟩ :=
    TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hrun.1.pl hSR.t_mono
  have hNj : ∀ j, j ≤ k → T'.pl.N j = T.pl.N j := fun j hj ↦ (hsc j hj).2.2.2.1
  have hβeq : (T'.pl.P (k + 1)).β = βnext := hrun.2.1
  have hNk1 : T'.pl.N (k + 1) = (T'.pl.P (k + 1)).N := by simp [Tower.TowerData.N]
  have hNst : ∀ j, 1 ≤ j → j ≤ k + 1 → NStar (T'.pl.P j).β ≤ T'.pl.N j :=
    hD.nStar_le_N_succ hrun.1.pl hrun.2.1 hlamR.1
  have hNsq : ∀ n, 1 ≤ n → n ≤ k → T'.pl.N n ^ 2 ≤ T'.pl.N (n + 1) :=
    hD.state.1.N_sq_le_succ hrun.1.pl hlamR.2.1
  have hN1 : T'.pl.N 1 = T.pl.N 1 := hNj 1 hk
  have hlogN4' : ∀ j, 1 ≤ j → j ≤ k + 1 → 4 ≤ Real.log (T'.pl.N j) := by
    intro j hj1 hjk
    rcases Nat.lt_or_ge j (k + 1) with hlt | hge
    · rw [hNj j (by omega)]; exact hlogN4 j hj1 (by omega)
    · have hj : j = k + 1 := by omega
      rw [hj, hNk1]; linarith [hlamR.2.1, hlogN4 k hk le_rfl]
  have htIn : T'.pl.tIn (k + 1) = T.pl.t k := by
    change T'.pl.t (k + 1 - 1) = _
    rw [Nat.add_sub_cancel]; exact (hsc k le_rfl).1
  have ht0 : 0 ≤ T.pl.t k := sfR_book_aux_t_nonneg hSR k le_rfl
  have hlen2 : t₁ - T.pl.t k ≤ 2 :=
    hfam_of_Lr_aux_len2 K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext hD t₁ hlenS
  have hpre2 : ∀ s ∈ Icc (T.pl.t k) t₁, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k s ∧
      StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k s :=
        fun s hs ↦ ⟨(hrecs s hs).1, (hrecs s hs).2.1⟩
  have hpreC : ∀ s ∈ Icc (T.pl.t k) t₁, Tower.StageCond T.pl T'.pl k s ∧
      StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k s ∧
      StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k s ∧ StageJets Cε T' k s :=
    fun s hs ↦ ⟨(hcar s hs).1.1, (hrecs s hs).1, (hrecs s hs).2.1, (hrecs s hs).2.2.1⟩
  obtain ⟨-, -, -, -, hψOm, -, -⟩ :=
    Tower.state_transport_aux_dict T.pl T'.pl k hrun.1.pl hk hSR.t_zero hSR.t_mono
  have hψ1 : ∀ v ∈ Icc 0 t₁, |deriv T'.pl.ψ v| ≤ 1 :=
    mu_L1_small_parked_ring_aux_psidot Cn T T' k (fun t' ht' ↦ (hψOm t' ht').1) hSR
      (fun s hs ↦ (hcar s hs).1)
  have h6 := hfam_of_Lr_aux_muL1 K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b T k
      βnext Λnext hD hNR hlogN4 hμthrR
    aPrev' c T' t₁ hrun hB' hreg hlamR hlenS htk hcar hrecs
  have hthrκ := hthrκR T' k hk hNst hNsq (by rw [hN1]; exact hD.basesmall.2.2.2.2.1)
      (by rw [hN1, hbase]; exact hD.basesmall.2.1) hGb1
  have hκC : ∀ u ∈ Icc (T.pl.t k) t₁, |(T'.nbg (k + 1) u).kappaC u / (κc * T'.conjFactor (k + 1) u)
      - 1| ≤ 1e-6 := fun u hu ↦
    ((kappaC_close_at (hD := hD) (c := c) (T' := T') (t₁ := t₁) (hrun := hrun)
      (hB' := hB') (hreg := hreg)
      (w := t₁) (hw := ⟨htk.le, le_rfl⟩) (hcar := hcar) (hpre := hrecs) (hmuS := h6)
      (hthrκ := hthrκ)) u hu).2
  have hEGc := hfam_of_Lr_aux_EGc K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b T k
      βnext Λnext hD hNR hlogN4 hμthrR hCrCn
    aPrev' c T' t₁ hrun hB' hreg hlamR htk.le hcar hpre2
  have hamp := ampwin_capAll_along K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrev' hD c T' t₁ hrun hB' hreg
    ⟨hpaL, hpaU⟩ hlen2 hcar hpreC hEGc hκC (h6 t₁ ⟨htk, le_rfl⟩)
  have h5 : ∃ CX : ℝ, 0 < CX ∧ CX ≤ (T'.pl.P (k + 1)).gauge (Cr (T'.pl.P (k + 1)).β) ∧
      ∀ s ∈ Icc (T.pl.t k) t₁,
      ∀ R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) s),
        T'.IsKinOnRing (k + 1) s R →
        ∀ t ∈ Icc (T.pl.t k) s, Layer.PhaseRegimeRing g (R.X t) (T'.pl.P (k + 1)).M
          (T'.pl.P (k + 1)).gammaStar CX
          ((T'.pl.P (k + 1)).gammaStar * (T'.pl.P (k + 1)).ell) := by
    have hβn0 : 0 < βnext := lt_of_lt_of_le (by positivity) hD.betafloor
    have hβn80 : βnext ≤ 1 / 80 := by
      obtain ⟨_, hβk80, -⟩ := hSR.beta_dyadic k k hk le_rfl le_rfl
      rcases hD.beta with hb | hb <;> rw [hb] <;> linarith
    have haP : 0 < aPrev' := lt_of_lt_of_le (by have := hSR.Aflat_pos k le_rfl; positivity) hpaL
    let pn : LayerParams := ⟨βnext, Λnext, T.pl.steerSched (k + 1), aPrev', hβn0, hβn80, haP⟩
    have hΛeq : (T'.pl.P (k + 1)).Λ = Λnext := hrun.2.2.2.2.2.2.1
    have hNeq : (T'.pl.P (k + 1)).N = pn.N := by
      unfold Layer.LayerParams.N Layer.LayerParams.m0; rw [hβeq, hΛeq]
    have hσk : T'.pl.sigmaFlat k = T.pl.sigmaFlat k := (hsc k le_rfl).2.2.2.2.2.2.2.1
    have hlamP : NStar pn.β ≤ pn.N ∧ 2 * Real.log (T.pl.N k) ≤ Real.log pn.N ∧
        T.pl.sigmaFlat k ≤ pn.N ^ (pn.β / 4) ∧ Real.exp 1 ≤ pn.N ∧
        T.pl.N k ≤ (Real.log pn.N / (2 * pn.β)) ^ (4 / (T.pl.P k).β) ∧
        5.07 * pn.β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log pn.N := by
      obtain ⟨h1, h2, h3, h4, h5', h6'⟩ := hlamR
      rw [hNeq, hβeq, hσk] at *
      exact ⟨h1, h2, h3, h4, h5', h6'⟩
    exact phaseRegime_along (hD := hD) (hlogN4 := hlogN4)
      (pn := pn) (hpnβ := rfl) (hpa := ⟨hpaL, hpaU⟩) (hlam := hlamP)
      (c := c) (T' := T') (t₁ := t₁) (hrun := hrun) (hB' := hB') (hreg := hreg) (hlen := hlen2)
        (hcar := hcar) (hpre := hpreC)
      (Ct := Ct) (hCt := hCt) (hCgR := hCgR)
  exact ⟨hamp.1, h5, h6⟩

/-- At slow time `8/5`, the growth of layer `k + 1` along a full run with gain exponent `LamHi` and
amplitude in the window is at most `exp(LamHi)`. -/
theorem hfam_of_Lr_aux_gain85_LamHi {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ)
    (Kc : ThrConsts)
    (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hNR : NodeRowsBound g κc Pr K hK χ₀ hχ η b Cr Cd En EnFloor NEn NCd Nrow)
    (hlogN4 : ∀ j, 1 ≤ j → j ≤ k → 4 ≤ Real.log (T.pl.N j))
    (hμthrR : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
      Real.log (T'.pl.N j) ^ 6 * T'.pl.N j ^ (3 / 4 * (T'.pl.P j).β) *
          (CshRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ *
              Real.log (T'.pl.P j).N ^ CshRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ *
            (T'.pl.P j).N ^ (-2 + 11 / 4 * (T'.pl.P j).β)) ≤ 1e-12 ∧
        Real.log (T'.pl.N j) ^ 6 * T'.pl.N j ^ (3 / 4 * (T'.pl.P j).β) *
          ((T'.gaugeL Cr j ^ 4 + 4 * T'.gaugeL Cr j ^ 2 + T'.gaugeL Cn j + 2) *
            (T'.pl.N j ^ (-2 + 2 * T'.betaL j) * T'.gaugeL Cn j)) ≤ 1e-12 ∧
        Real.log (T'.pl.N j) ^ 6 * T'.pl.N j ^ (3 / 4 * (T'.pl.P j).β) *
          (T'.pl.N j ^ (-4 + 4 * T'.betaL j) * T'.gaugeL Cn j ^ 3) ≤ 1e-12)
    (hCrCn : ∀ β : ℝ, Cr β ≤ Cn β)
    (hlam : ∀ (aPrev' : ℝ) (c : Tower.ControlMember Tower.flatScheme)
      (T' : TowerData g κc Pr) (t₁ : ℝ),
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext (T.LamHi k) aPrev' t₁ →
      (NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
        Real.log ((T'.pl.P (k + 1)).N) ∧
      T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
      Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
      T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β) ∧
      5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N))) :
    ∀ (aPrev' : ℝ) (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr),
      c.D ≤ (if k = 1 then rbD2 else rsD2) →
      κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ aPrev' →
      aPrev' ≤ κc * (Real.exp 0.123 * T.pl.Aflat k) →
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext (T.LamHi k) aPrev'
        (T'.pl.t (k + 1)) →
      T'.BaseOKRing Cn b → T'.RunRegular k (T'.pl.t (k + 1)) →
      (∀ s ∈ Icc (T.pl.t k) (T'.pl.t (k + 1)),
        StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k s ∧
        StageCarried Cn T T' k s) →
      T'.pl.t (k + 1) - T.pl.t k ≤ 2 →
      T.pl.t k ≤ T'.pl.ofSlow k (8 / 5) → T'.pl.ofSlow k (8 / 5) ≤ T'.pl.t (k + 1) →
      T'.pl.growth (k + 1) (T'.pl.ofSlow k (8 / 5)) ≤ Real.exp (T.LamHi k) := by
  intro aPrev' c T' _ hpaL hpaU hrun hB' hreg hrec hlen hlo hhi
  have htk : T.pl.t k ≤ T'.pl.t (k + 1) := hlo.trans hhi
  have hEGc := hfam_of_Lr_aux_EGc K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b T k
      βnext (T.LamHi k) hD hNR hlogN4 hμthrR hCrCn
    aPrev' c T' (T'.pl.t (k + 1)) hrun hB' hreg (hlam aPrev' c T' _ hrun) htk
      (fun s hs ↦ (hrec s hs).2)
    (fun s hs ↦ ⟨(hrec s hs).1.2.2.1, (hrec s hs).1.2.2.2.1⟩)
  have hg := gain_le_LamHi K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext (T.LamHi k) aPrev'
      hD c T' (T'.pl.t (k + 1))
    hrun hB' ⟨hpaL, hpaU⟩ hrec hEGc hlen (T'.pl.ofSlow k (8 / 5)) ⟨hlo, hhi⟩
  exact (abs_le.1 hg).2.trans (Real.exp_le_exp.2 (by norm_num))

end Tower
end EulerBlowup.Ring
