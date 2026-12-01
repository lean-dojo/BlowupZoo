/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.StageStep.StepRecords.Suppliers
import BoussinesqBlowup.StageStep.NextStage.ManoeuvreBudget
import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates.ScheduleSizes
import EulerBlowup.StageStep.NextStage.RunDressed.Manoeuvre

import EulerBlowup.StageStep.NextStage.GrowingJacobianBound.TraceGauge
public import EulerBlowup.StageStep.NextStage.Drive.WindowEstimates

/-!
# Strict H2 bounds for the growing layer

`growing_H2strict_ring` proves the H2 bounds of the growing child with strict inequalities, on the
deformation and on the length of the wave vector, which the open half of the chain step needs. The
step is short against the grandparent rate, the integrated parent shear is at most
`7.01 / psi0 (k + 1)` (`growing_H2strict_ring_s_root_1_aux_lever7`), and the deformation of the
child stays below `10 / psi0 (k + 1)` (`growing_H2strict_ring_s_root_1_cell_deform`). The trace
gauge and the bounds on the child background field are in
`EulerBlowup.StageStep.NextStage.GrowingJacobianBound.TraceGauge`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower
open BoussinesqBlowup.Layer
section Chain
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
  (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts)
  (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)

/-- The step is short against the grandparent rate: `sigmaFlat (k - 1) (w - t k) ≤ 1.2`. -/
private theorem growing_H2strict_ring_s_for_3_aux_sig1
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (t₁ : ℝ) (hera : t₁ - T.pl.t k ≤ T.pl.varsigma k) (w : ℝ) (hw : w ∈ Icc (T.pl.t k) t₁) :
    T.pl.sigmaFlat (k - 1) * (w - T.pl.t k) ≤ 1.2 := by
  have hκ := hD.kpos
  have hk := hD.hk
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hlast⟩ :=
    schedule_sizes_ring (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) T Cn k hD.state
  obtain ⟨-, h12, -⟩ := hlast k hk le_rfl
  have hσ0 : 0 ≤ T.pl.sigmaFlat (k - 1) := by
    unfold Tower.TowerData.sigmaFlat; exact Real.sqrt_nonneg _
  have hdur : w - T.pl.t k ≤ T.pl.varsigma k := by linarith [hw.2]
  exact (mul_le_mul_of_nonneg_left hdur hσ0).trans h12

/-- The gauge residual `AM` integrated over the step is at most `5·10⁻⁵ psi0 (k + 1)`. -/
private theorem growing_H2strict_ring_s_nr_1_aux_AMsmall
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hlam : NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
      Real.log ((T'.pl.P (k + 1)).N) ∧
      T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
      Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
      T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β) ∧
      5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N))
    (hpa : κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ aPrevNext ∧
      aPrevNext ≤ κc * (Real.exp 0.123 * T.pl.Aflat k))
    (hera : t₁ - T.pl.t k ≤ T.pl.varsigma k)
    (AM : ℝ)
    (hAM_def : AM = T'.gaugeL Cn k * (T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k) +
      T'.gaugeL Cn (k + 1) * (T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) *
        T'.gaugeL Cn (k + 1)))
    (w : ℝ) (hw : w ∈ Icc (T.pl.t k) t₁) :
    AM * (w - T.pl.t k) ≤ 5e-5 * T'.pl.psi0 (k + 1) := by
  obtain ⟨hκ, hk, -, -, -, -, -, -, -, hlay, -, -, hψ0, -, -, -⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ w hD hrun hw
  have hSR := hD.state.1
  obtain ⟨hag, hβ', -⟩ := id hrun
  obtain ⟨hsc, -, -, -, -, -⟩ :=
    Tower.state_transport_aux_dict T.pl T'.pl k hag.pl hk hSR.t_zero hSR.t_mono
  have hPk : T'.pl.P k = T.pl.P k := (hsc k le_rfl).2.2.1
  have hNk' : T'.pl.N k = (T'.pl.P k).N := by simp [Tower.TowerData.N, show k ≠ 0 by omega]
  have hNk1 : T'.pl.N (k + 1) = (T'.pl.P (k + 1)).N := by simp [Tower.TowerData.N]
  have he1 : (1 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have key : ∀ p : Layer.LayerParams, Tower.NthrAbs p.β (Cε p.β) ≤ p.N →
      Real.log p.N ^ Cn p.β * (p.N ^ (-2 + 2 * p.β) * Real.log p.N ^ Cn p.β) ≤
        1e-12 * p.N ^ (-(1 : ℝ)) := by
    intro p hthr
    have hβ := p.β_pos
    have hβ1 := p.β_le
    obtain ⟨hNe, -, hX⟩ := Tower.nthrAbs_spec _ _ _ hthr hβ hβ1
    have hN0 : 0 < p.N := p.N_pos
    have hN1 : 1 ≤ p.N := he1.trans hNe
    have hL1 : 1 ≤ Real.log p.N := by rw [Real.le_log_iff_exp_le hN0]; exact hNe
    have hL0 : 0 ≤ Real.log p.N := zero_le_one.trans hL1
    have hC0 : 0 ≤ Cn p.β := by
      have h1 := hD.cg p.β hβ hβ1; have h2 := hD.cn p.β; have : 0 < 8 / p.β :=
        div_pos (by norm_num) hβ; linarith
    have hGE : Real.log p.N ^ Cn p.β ≤ Real.log p.N ^ Cε p.β :=
      Real.rpow_le_rpow_of_exponent_le hL1 (hD.ceps p.β)
    have hG0 : 0 ≤ Real.log p.N ^ Cn p.β := Real.rpow_nonneg hL0 _
    have rp : ∀ a c : ℝ, p.N ^ a * p.N ^ c = p.N ^ (a + c) := fun a c ↦ (Real.rpow_add hN0 a c).symm
    set X : ℝ := p.N ^ (-(p.β / 2)) * Real.log p.N ^ Cε p.β with hXdef
    have hX0 : 0 ≤ X := mul_nonneg (Real.rpow_nonneg hN0.le _) (Real.rpow_nonneg hL0 _)
    have hq : 1 ≤ (Real.log p.N / p.β) ^ 2 := by
      have : 1 ≤ Real.log p.N / p.β := by rw [le_div_iff₀ hβ]; linarith
      exact one_le_pow₀ this
    have hX6 : X ≤ 1e-6 := by
      have : X * 1 ≤ X * (Real.log p.N / p.β) ^ 2 := mul_le_mul_of_nonneg_left hq hX0
      linarith
    have hE : Real.log p.N ^ Cε p.β = X * p.N ^ (p.β / 2) := by
      rw [hXdef, mul_right_comm, rp, show -(p.β / 2) + p.β / 2 = 0 by ring, Real.rpow_zero, one_mul]
    have ha : p.N ^ (-2 + 2 * p.β) * (p.N ^ (p.β / 2)) ^ 2 = p.N ^ (-2 + 3 * p.β) := by grind
    have hNa : p.N ^ (-2 + 3 * p.β) ≤ p.N ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have hNr0 : 0 ≤ p.N ^ (-2 + 2 * p.β) := Real.rpow_nonneg hN0.le _
    calc Real.log p.N ^ Cn p.β * (p.N ^ (-2 + 2 * p.β) * Real.log p.N ^ Cn p.β)
        ≤ Real.log p.N ^ Cε p.β * (p.N ^ (-2 + 2 * p.β) * Real.log p.N ^ Cε p.β) :=
          mul_le_mul hGE (mul_le_mul_of_nonneg_left hGE hNr0) (mul_nonneg hNr0 hG0) (hG0.trans hGE)
      _ = X ^ 2 * (p.N ^ (-2 + 2 * p.β) * (p.N ^ (p.β / 2)) ^ 2) := by rw [hE]; ring
      _ = X ^ 2 * p.N ^ (-2 + 3 * p.β) := by rw [ha]
      _ ≤ (1e-6) ^ 2 * p.N ^ (-(1 : ℝ)) :=
          mul_le_mul (pow_le_pow_left₀ hX0 hX6 2) hNa (Real.rpow_nonneg hN0.le _) (by norm_num)
      _ = 1e-12 * p.N ^ (-(1 : ℝ)) := by norm_num
  have hthrk : Tower.NthrAbs (T'.pl.P k).β (Cε (T'.pl.P k).β) ≤ (T'.pl.P k).N := by
    rw [hPk]
    have h1 := hD.thr k hk le_rfl
    have hNkeq : T.pl.N k = (T.pl.P k).N := by simp [Tower.TowerData.N, show k ≠ 0 by omega]
    rw [hNkeq] at h1
    exact (hD.nabs _ (T.pl.P k).β_pos).trans h1
  have hβpos : 0 < βnext := by rw [← hβ']; exact (T'.pl.P (k + 1)).β_pos
  have hthrk1 : Tower.NthrAbs (T'.pl.P (k + 1)).β (Cε (T'.pl.P (k + 1)).β) ≤
      (T'.pl.P (k + 1)).N := by
    rw [hβ']; exact (hD.nabs βnext hβpos).trans hlam.1
  have hTk := key (T'.pl.P k) hthrk
  have hTk1 := key (T'.pl.P (k + 1)) hthrk1
  obtain ⟨hNe, -, -⟩ := Tower.nthrAbs_spec _ _ _ hthrk (T'.pl.P k).β_pos (T'.pl.P k).β_le
  obtain ⟨hNe1, -, -⟩ := Tower.nthrAbs_spec _ _ _ hthrk1 (T'.pl.P (k + 1)).β_pos
      (T'.pl.P (k + 1)).β_le
  have hN0 : 0 < (T'.pl.P k).N := (T'.pl.P k).N_pos
  have hN10 : 0 < (T'.pl.P (k + 1)).N := (T'.pl.P (k + 1)).N_pos
  have hN1 : 1 ≤ (T'.pl.P k).N := he1.trans hNe
  have hNkT : T.pl.N k = (T'.pl.P k).N := by rw [← (hsc k le_rfl).2.2.2.1]; exact hNk'
  have hNkN : (T'.pl.P k).N ≤ (T'.pl.P (k + 1)).N := by
    have h2 := hlam.2.1
    rw [hNkT] at h2
    have hlogk : 0 ≤ Real.log (T'.pl.P k).N := Real.log_nonneg hN1
    exact (Real.log_le_log_iff hN0 hN10).1 (by linarith)
  have hinv : (T'.pl.P (k + 1)).N ^ (-(1 : ℝ)) ≤ (T'.pl.P k).N ^ (-(1 : ℝ)) := by
    rw [Real.rpow_neg_one, Real.rpow_neg_one]; exact inv_anti₀ hN0 hNkN
  have hgauge : ∀ (C : ℝ → ℝ) (m : ℕ), T'.gaugeL C m = Real.log (T'.pl.P m).N ^ C (T'.pl.P m).β :=
    fun C m ↦ by
    rfl
  have hεdef : T'.epsJRing Cε k = T'.pl.N k ^ (-(3 * (T'.pl.P k).β / 2)) * T'.gaugeL Cε k := by
    unfold TowerData.epsJRing; rw [ite_eq_right (by omega)]
  have hEk1 : 1 ≤ T'.gaugeL Cε k := by
    rw [hgauge Cε k]
    have hL1 : 1 ≤ Real.log (T'.pl.P k).N := by rw [Real.le_log_iff_exp_le hN0]; exact hNe
    have hC0 : 0 ≤ Cε (T'.pl.P k).β := by
      have hβ := (T'.pl.P k).β_pos
      have h1 := hD.cg _ hβ (T'.pl.P k).β_le; have h2 := hD.cn (T'.pl.P k).β; have h3 :=
        hD.ceps (T'.pl.P k).β
      have : 0 < 8 / (T'.pl.P k).β := div_pos (by norm_num) hβ
      linarith
    exact Real.one_le_rpow hL1 hC0
  have hεlow : (T'.pl.P k).N ^ (-(1 : ℝ)) ≤ T'.epsJRing Cε k := by
    rw [hεdef, hNk']
    have h1 : (T'.pl.P k).N ^ (-(1 : ℝ)) ≤ (T'.pl.P k).N ^ (-(3 * (T'.pl.P k).β / 2)) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by have := (T'.pl.P k).β_le; linarith)
    calc (T'.pl.P k).N ^ (-(1 : ℝ)) = (T'.pl.P k).N ^ (-(1 : ℝ)) * 1 := (mul_one _).symm
      _ ≤ (T'.pl.P k).N ^ (-(3 * (T'.pl.P k).β / 2)) * T'.gaugeL Cε k :=
          mul_le_mul h1 hEk1 zero_le_one (Real.rpow_nonneg hN0.le _)
  have hε0 : 0 ≤ T'.epsJRing Cε k := (Real.rpow_nonneg hN0.le _).trans hεlow
  have hAM : AM ≤ 2e-12 * T'.epsJRing Cε k := by
    rw [hAM_def]
    simp only [hgauge, hNk', hNk1]
    calc _ ≤ 1e-12 * (T'.pl.P k).N ^ (-(1 : ℝ)) +
          1e-12 * (T'.pl.P (k + 1)).N ^ (-(1 : ℝ)) := add_le_add hTk hTk1
      _ ≤ 1e-12 * T'.epsJRing Cε k + 1e-12 * T'.epsJRing Cε k :=
          add_le_add (mul_le_mul_of_nonneg_left hεlow (by norm_num))
            (mul_le_mul_of_nonneg_left (hinv.trans hεlow) (by norm_num))
      _ = _ := by ring
  obtain ⟨fA, ρ, hG, hfA, -, -⟩ :=
    TowerEstimates.TowerData.schedule_prefix T.pl k hSR.toStateCore
  obtain ⟨hA5, -, -, -, -, -⟩ := Tower.Schedule.steer_small_facts_aux fA ρ hG
  have hσ1 : 1 ≤ T'.pl.sigmaFlat k := by
    rw [(hlay k le_rfl).2.2.2.1]
    have h5 : (1e5 : ℝ) ≤ T.pl.frakA k := by rw [← hfA k le_rfl]; exact hA5 k
    unfold Tower.TowerData.sigmaFlat
    have : (1 : ℝ) ≤ κc * T.pl.Aflat k := by unfold Tower.TowerData.frakA at h5; linarith
    exact Real.one_le_sqrt.mpr this
  have hlin := growing_H2strict_ring_s_for_3_aux_lin K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k
      βnext Λnext aPrevNext hD c T' t₁ hrun hpa hera w hw
  have hwtk : 0 ≤ w - T.pl.t k := sub_nonneg.mpr hw.1
  calc AM * (w - T.pl.t k) ≤
        (2e-12 * T'.epsJRing Cε k) * (w - T.pl.t k) := mul_le_mul_of_nonneg_right hAM hwtk
    _ ≤ (2e-12 * (T'.epsJRing Cε k * T'.pl.sigmaFlat k)) * (w - T.pl.t k) := by
        refine mul_le_mul_of_nonneg_right ?_ hwtk
        have : T'.epsJRing Cε k * 1 ≤ T'.epsJRing Cε k * T'.pl.sigmaFlat k :=
          mul_le_mul_of_nonneg_left hσ1 hε0
        linarith
    _ = 2e-12 * (T'.epsJRing Cε k * T'.pl.sigmaFlat k * (w - T.pl.t k)) := by ring
    _ ≤ 2e-12 * (1e-3 * T'.pl.psi0 (k + 1)) := mul_le_mul_of_nonneg_left hlin (by norm_num)
    _ ≤ 5e-5 * T'.pl.psi0 (k + 1) := by linarith [hψ0.le]

/-- Lever bound on the integrated parent shear used for the H2 estimate:
`∫ |Omega k| ≤ 7.01 / psi0 (k + 1)` over `[tk, ts]`. -/
private theorem growing_H2strict_ring_s_root_1_aux_lever7 (T' : TowerData g κc Pr) (tk ts : ℝ)
    (htks : tk ≤ ts) (htkms : tk ≤ T'.pl.manStart (k + 1))
    (hκ : 0 < κc) (hψ0 : 0 < T'.pl.psi0 (k + 1))
    (hΩc : ContinuousOn (T'.pl.Omega k) (Icc tk ts)) (hΩ0 : ∀ u ∈ Icc tk ts, 0 ≤ T'.pl.Omega k u)
    (hwin0 : ∀ u ∈ Icc tk (min ts (T'.pl.manStart (k + 1))), T'.pl.Omega k u = 0)
    (hAms : T'.pl.manStart (k + 1) ≤ ts → 0 < T'.pl.Agrad k (T'.pl.manStart (k + 1)) ∧
      Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) ≤ Real.exp 0.0032 * T'.pl.sigmaFlat k)
    (helapsed : T'.pl.manStart (k + 1) ≤ ts →
      (ts - T'.pl.manStart (k + 1)) * (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k) ≤ 3.8)
    (hCc : T'.pl.manStart (k + 1) ≤ ts →
      ContinuousOn (T'.pl.childC k) (Icc (T'.pl.manStart (k + 1)) ts))
    (hC7 : T'.pl.manStart (k + 1) ≤ ts → ∀ u ∈ Icc (T'.pl.manStart (k + 1)) ts,
      |T'.pl.childC k u| ≤ 7)
    (hCms : T'.pl.manStart (k + 1) ≤ ts → 0 ≤ T'.pl.childC k (T'.pl.manStart (k + 1)))
    (hid : T'.pl.manStart (k + 1) ≤ ts → T'.pl.Omega k (T'.pl.manStart (k + 1)) = 0 ∧
      ∃ Λf ηf : ℝ → ℝ, ContDiffOn ℝ 1 Λf (Icc (T'.pl.manStart (k + 1)) ts) ∧
      ContDiffOn ℝ 1 ηf (Icc (T'.pl.manStart (k + 1)) ts) ∧
      (∀ u ∈ Ioo (T'.pl.manStart (k + 1)) ts, DifferentiableAt ℝ (T'.pl.childC k) u ∧
        deriv (T'.pl.childC k) u / T'.pl.varpiS k -
            (T'.pl.Omega k u - T'.pl.Omega k (T'.pl.manStart (k + 1))) /
              Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) =
          Λf u * T'.pl.childC k u + ηf u) ∧
      (∀ u ∈ Icc (T'.pl.manStart (k + 1)) ts,
        (k = 1 → |Λf u| ≤ 3.2e-4 ∧ |ηf u| ≤ 1e-10) ∧ (2 ≤ k → |Λf u| ≤ 4e-12 ∧ |ηf u| ≤ 1e-10)))
    (hk : 1 ≤ k) :
    ∫ τ in tk..ts, |T'.pl.Omega k τ| ≤ 7.01 / T'.pl.psi0 (k + 1) :=
  (integral_abs_Omega_le_of_childC_le k T' tk ts htks htkms hκ hψ0 hΩc hΩ0 hwin0 hAms
    helapsed hCc hC7 hCms 7
    (by norm_num) (fun hms ↦ (abs_le.mp (hC7 hms ts ⟨hms, le_rfl⟩)).2) hid hk).trans
    (div_le_div_of_nonneg_right (by norm_num) hψ0.le)

/-- Total conjugated shear of the layers up to `k` over any subinterval of the step: at most
`LO + exp (10⁻⁷) · 7.01 / psi0 (k + 1)`. -/
private theorem growing_H2strict_ring_s_nr_1_aux_strainSum
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hreg : T'.RunRegular k t₁) (LO : ℝ) (w : ℝ) (hw : w ∈ Icc (T.pl.t k) t₁) (hlt : T.pl.t k < w)
    (hcar : ∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s)
    (hrec : ∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
      StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
      Tower.StageH2 T'.pl k u)
    (hman : T'.pl.manStart (k + 1) ≤ w → DressedManoeuvreRing T' k w t₁)
    (hentry : T'.pl.manStart (k + 1) ≤ w →
        (0 < T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ∧
          0 ≤ T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) ∧
          |T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
              (T'.pl.manStart (k + 1)) - Real.sqrt 2| ≤ 1 / 50 ∧
          T'.pl.psi0 (k + 1) ≤ 1 / 100 ∧ T'.pl.Agrad k (T'.pl.manStart (k + 1)) ≤
              Real.exp 0.0064 * T.pl.Aflat k ∧
          T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
              (T'.pl.manStart (k + 1)) ∈ Icc (0 : ℝ) (3 / 2)) ∧
        (w - T'.pl.manStart (k + 1)) * (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k) ≤ 3.8)
    (hcap : ∀ u ∈ Icc (T.pl.t k) w, T'.pl.manStart (k + 1) ≤ u → T'.pl.childC k u ≤ 7)
    (hwinF : ∀ u ∈ Icc (T.pl.t k) (min w (T'.pl.manStart (k + 1))), T'.pl.tauTilt k u = 0 ∧
              T'.pl.Omega k u = 0 ∧ T'.pl.xiN k u = (T'.pl.xiN k u 1) • e 1 ∧
        0 < T'.pl.xiN k u 1 ∧ 0 < inner ℝ (perp (T'.pl.xiN (k + 1) u)) (T'.pl.xiN k u) ∧
              -1 ≤ T'.pl.childZ k u ∧
        T'.pl.childZ k u ≤ 1 ∧ 0.993 ≤ T'.pl.khat k u ∧ T'.pl.khat k u ≤ 1.0001)
    (hold : ∀ u ∈ Icc (T.pl.t k) w,
              (∑ j ∈ Finset.range k, |T'.conjFactor j u * T'.pl.Omega j u|) * (w - T.pl.t k) ≤ LO)
    (hrecs : StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k w ∧
              T'.LnodeGrow Cd (k + 1) (T'.pl.tIn (k + 1)) w ∧
        TowerEstimates.TowerData.ClassFacts T'.pl k w ∧
              (∀ m, 1 ≤ m → m ≤ k → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cn m w)) :
    ∀ s ∈ Icc (T.pl.t k) w, ∀ u ∈ Icc (T.pl.t k) w, s ≤ u →
      (∫ σ in s..u, ∑ i ∈ Finset.range (k + 1), |T'.conjFactor i σ * T'.pl.Omega i σ|) ≤
              LO + Real.exp 1e-7 * (7.01 / T'.pl.psi0 (k + 1)) := by
  obtain ⟨hκ, hk, htk', ht0D, htkw, hwt1, -, -, -, hlay, -, -, hψ0, -, -, -⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ w hD hrun hw
  obtain ⟨hcA, -, hcpos⟩ :=
    growing_H2strict_ring_s_lit3_2_aux_ampReg K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext
        Λnext aPrevNext hD c T' t₁ hrun hreg w hw hcar
  have hSR := hD.state.1
  set ms := T'.pl.manStart (k + 1)
  have hti : ∀ i j, i ≤ j → j ≤ k → T.pl.t i ≤ T.pl.t j := fun i j hij hj ↦ by
    rcases eq_or_lt_of_le hij with h | h
    · rw [h]
    · exact (hSR.t_mono (show i ∈ {i | i ≤ k} by change i ≤ k; omega)
          (show j ∈ {i | i ≤ k} from hj) h).le
  have ht0 : 0 ≤ T.pl.t k := by rw [← hSR.t_zero]; exact hti 0 k (Nat.zero_le k) le_rfl
  have htin : ∀ m, m ≤ k + 1 → T'.pl.tIn m ≤ T.pl.t k := fun m hm ↦ by
    change T'.pl.t (m - 1) ≤ T.pl.t k; rw [(hlay (m - 1) (by omega)).2.2.1]; exact hti (m - 1) k
        (by omega) le_rfl
  have hcont := stage_strain_boundR_aux_cont K hK χ₀ hχ η b T k βnext Λnext aPrevNext c T'
      t₁ hrun ht0 htin
  have hΩc : ContinuousOn (T'.pl.Omega k) (Icc (T.pl.t k) w) :=
    (hcont k le_rfl).mono (Icc_subset_Icc le_rfl hwt1)
  have hΩ0 : ∀ u ∈ Icc (T.pl.t k) w, 0 ≤ T'.pl.Omega k u := fun u hu ↦
    (hrecs.2.2.1.leverClock u ⟨by rw [htk']; exact hu.1, hu.2⟩).1
  have hwin0 : ∀ u ∈ Icc (T.pl.t k) (min w ms), T'.pl.Omega k u = 0 := fun u hu ↦ (hwinF u hu).2.1
  have hAms : ms ≤ w → 0 < T'.pl.Agrad k ms ∧ Real.sqrt (κc * T'.pl.Agrad k ms) ≤
      Real.exp 0.0032 * T'.pl.sigmaFlat k := by
    intro hms
    have hSC := hrecs.1.1
    have hAf : 0 < T'.pl.Aflat k := (hlay k le_rfl).1
    have hAfk : T'.pl.Aflat k = T.pl.Aflat k := (hlay k le_rfl).2.1
    obtain ⟨hlo, -⟩ := hSC.2.2.2.2.1 ms ⟨ht0D.le, hms⟩
    rw [le_div_iff₀ hAf] at hlo
    have hApos : 0 < T'.pl.Agrad k ms := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hAf) hlo
    refine ⟨hApos, ?_⟩
    have hexit : T'.pl.Agrad k ms ≤ Real.exp 0.0064 * T.pl.Aflat k := (hentry hms).1.2.2.2.2.1
    have h1 : κc * T'.pl.Agrad k ms ≤ Real.exp 0.0064 * (κc * T'.pl.Aflat k) := by
      rw [hAfk]; have := mul_le_mul_of_nonneg_left hexit hκ.le; linarith
    calc Real.sqrt (κc * T'.pl.Agrad k ms) ≤
          Real.sqrt (Real.exp 0.0064 * (κc * T'.pl.Aflat k)) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt (Real.exp 0.0064) * T'.pl.sigmaFlat k := by
        rw [Real.sqrt_mul (Real.exp_pos _).le]; rfl
      _ = Real.exp 0.0032 * T'.pl.sigmaFlat k := by rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; norm_num
  have helapsed : ms ≤ w → (w - ms) * (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k) ≤ 3.8 :=
    fun hms ↦ (hentry hms).2
  have hxiNc : ∀ m, 1 ≤ m → m ≤ k + 1 → ContinuousOn (T'.pl.xiN m) (Icc (T.pl.t k) w) := by
    intro m hm1 hm
    have h := (hreg.xi m hm1 hm).mono (Icc_subset_Icc (htin m hm) hwt1)
    have hNpos : 0 < T'.pl.N m := by
      unfold Tower.TowerData.N; split_ifs
      · exact T'.pl.base.N0_pos
      · unfold Layer.LayerParams.N; exact Real.exp_pos _
    have hfun : T'.pl.xiN m = fun t ↦ (T'.pl.N m)⁻¹ • T'.pl.xi m t := by
      funext t; unfold Tower.TowerData.xi
      rw [smul_smul, inv_mul_cancel₀ hNpos.ne', one_smul]
    rw [hfun]; exact (continuousOn_const (c := (T'.pl.N m)⁻¹)).smul h
  have hCc : ms ≤ w → ContinuousOn (T'.pl.childC k) (Icc ms w) := by
    intro hms
    have hkhat : ∀ u ∈ Icc ms w, 0.991 ≤ T'.pl.khat k u := by
      obtain ⟨-, -, -, -, -, -, hkh, -⟩ := hman hms
      exact fun u hu ↦ (hkh u hu).1
    have hI : Icc ms w ⊆ Icc (T.pl.t k) w := Icc_subset_Icc ht0D.le le_rfl
    have h1 := (hxiNc (k + 1) (by omega) le_rfl).mono hI
    have h2 := (hxiNc k hk (by omega)).mono hI
    have hperp_c : Continuous (fun v : R2 ↦ perp v) := Tower.frame2D_facts_aux_perp_continuous
    have hu : ContinuousOn (fun t ↦ (‖T'.pl.xiN k t‖)⁻¹ • T'.pl.xiN k t) (Icc ms w) := by
      refine (ContinuousOn.inv₀ h2.norm fun t ht h0 ↦ ?_).smul h2
      have hk0 := hkhat t ht
      unfold Tower.TowerData.khat at hk0
      rw [norm_eq_zero.mp h0, norm_zero, inv_zero, zero_smul, inner_zero_right] at hk0
      linarith
    have hnum : ContinuousOn (fun t ↦
        inner ℝ (T'.pl.xiN (k + 1) t) ((‖T'.pl.xiN k t‖)⁻¹ • T'.pl.xiN k t)) (Icc ms w) :=
      h1.inner hu
    have hden : ContinuousOn (fun t ↦
        inner ℝ (perp (T'.pl.xiN (k + 1) t)) ((‖T'.pl.xiN k t‖)⁻¹ • T'.pl.xiN k t)) (Icc ms w) :=
      (hperp_c.comp_continuousOn h1).inner hu
    have hden0 : ∀ t ∈ Icc ms w,
        inner ℝ (perp (T'.pl.xiN (k + 1) t)) ((‖T'.pl.xiN k t‖)⁻¹ • T'.pl.xiN k t) ≠ 0 := by
      intro t ht h0; have hk0 :=
        hkhat t ht; unfold Tower.TowerData.khat at hk0; rw [h0] at hk0; linarith
    unfold Tower.TowerData.childC
    exact (continuousOn_const.mul hnum).div hden hden0
  have hC7 : ms ≤ w → ∀ u ∈ Icc ms w, |T'.pl.childC k u| ≤ 7 := by
    intro hms u hu
    obtain ⟨-, -, -, -, -, -, -, -, hlowC, -⟩ := hman hms
    have h1 := hlowC u hu
    have h2 := hcap u ⟨ht0D.le.trans hu.1, hu.2⟩ hu.1
    rw [abs_le]; constructor <;> linarith
  have hCms : ms ≤ w → 0 ≤ T'.pl.childC k ms := by
    intro hms
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hout, -⟩ := id hrun
    rw [hout (hms.trans hwt1)]
    exact mul_nonneg (by unfold Tower.TowerData.entryXOf; split_ifs <;> norm_num) hψ0.le
  have hid := fun hms : ms ≤ w ↦ (hman hms).2.2.2.2.2.2.2.2.2.2.2
  have hlev := growing_H2strict_ring_s_root_1_aux_lever7 k T' (T.pl.t k) w htkw ht0D.le hκ hψ0 hΩc
      hΩ0 hwin0 hAms helapsed hCc hC7 hCms hid hk
  intro s hs u hu hsu
  have hIsu : Icc s u ⊆ Icc (T.pl.t k) w := Icc_subset_Icc hs.1 hu.2
  have hgc : ContinuousOn (fun σ ↦ ∑ i ∈ Finset.range k, |T'.conjFactor i σ * T'.pl.Omega i σ|)
      (Icc (T.pl.t k) w) :=
    continuousOn_finsetSum (Finset.range k) (fun i hi ↦
      continuous_abs.comp_continuousOn (hcA i (Finset.mem_range.mp hi).le))
  have hhc : ContinuousOn (fun σ ↦ |T'.conjFactor k σ * T'.pl.Omega k σ|) (Icc (T.pl.t k) w) :=
    continuous_abs.comp_continuousOn (hcA k le_rfl)
  have hgi : IntervalIntegrable (fun σ ↦ ∑ i ∈ Finset.range k,
      |T'.conjFactor i σ * T'.pl.Omega i σ|) volume s u :=
    (hgc.mono hIsu).intervalIntegrable_of_Icc hsu
  have hhi : IntervalIntegrable (fun σ ↦ |T'.conjFactor k σ * T'.pl.Omega k σ|) volume s u :=
    (hhc.mono hIsu).intervalIntegrable_of_Icc hsu
  have hsplit : (∫ σ in s..u, ∑ i ∈ Finset.range (k + 1), |T'.conjFactor i σ * T'.pl.Omega i σ|) =
      (∫ σ in s..u, ∑ i ∈ Finset.range k, |T'.conjFactor i σ * T'.pl.Omega i σ|) + ∫ σ in s..u,
        |T'.conjFactor k σ * T'.pl.Omega k σ| := by
    rw [← intervalIntegral.integral_add hgi hhi]
    exact intervalIntegral.integral_congr fun σ _ ↦ Finset.sum_range_succ _ _
  have hwtk : 0 < w - T.pl.t k := sub_pos.mpr hlt
  have hLO0 : 0 ≤ LO := by
    have h := hold w ⟨hlt.le, le_rfl⟩
    have h0 : 0 ≤ (∑ j ∈ Finset.range k, |T'.conjFactor j w * T'.pl.Omega j w|) * (w - T.pl.t k) :=
      mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hwtk.le
    linarith
  have holdI : (∫ σ in s..u, ∑ i ∈ Finset.range k, |T'.conjFactor i σ * T'.pl.Omega i σ|) ≤ LO := by
    have hb : ∀ σ ∈ Set.uIoc s u, ‖∑ i ∈ Finset.range k, |T'.conjFactor i σ * T'.pl.Omega i σ|‖ ≤
        LO / (w - T.pl.t k) := by
      intro σ hσ
      rw [Set.uIoc_of_le hsu] at hσ
      have hσ' : σ ∈ Icc (T.pl.t k) w := ⟨hs.1.trans hσ.1.le, hσ.2.trans hu.2⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
          le_div_iff₀ hwtk]
      exact hold σ hσ'
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [abs_of_nonneg (sub_nonneg.mpr hsu)] at h1
    calc (∫ σ in s..u, ∑ i ∈ Finset.range k, |T'.conjFactor i σ * T'.pl.Omega i σ|)
        ≤ ‖∫ σ in s..u, ∑ i ∈ Finset.range k, |T'.conjFactor i σ * T'.pl.Omega i σ|‖ :=
          Real.le_norm_self _
      _ ≤ LO / (w - T.pl.t k) * (u - s) := h1
      _ ≤ LO / (w - T.pl.t k) * (w - T.pl.t k) :=
          mul_le_mul_of_nonneg_left (by linarith [hs.1, hu.2]) (div_nonneg hLO0 hwtk.le)
      _ = LO := div_mul_cancel₀ LO hwtk.ne'
  have hlevI : (∫ σ in s..u, |T'.conjFactor k σ * T'.pl.Omega k σ|) ≤
      Real.exp 1e-7 * (7.01 / T'.pl.psi0 (k + 1)) := by
    have hpt : ∀ σ ∈ Icc s u, |T'.conjFactor k σ * T'.pl.Omega k σ| ≤
        Real.exp 1e-7 * |T'.pl.Omega k σ| := by
      intro σ hσ
      have hσ' : σ ∈ Icc (T.pl.t k) w := hIsu hσ
      have hcj := ((hrec σ hσ').2.2.1 k le_rfl).conj.2
      rw [abs_mul, abs_of_pos (hcpos k le_rfl σ hσ')]
      exact mul_le_mul_of_nonneg_right hcj (abs_nonneg _)
    have hΩi : IntervalIntegrable (fun σ ↦ |T'.pl.Omega k σ|) volume (T.pl.t k) w :=
      (continuous_abs.comp_continuousOn hΩc).intervalIntegrable_of_Icc htkw
    have hΩisu : IntervalIntegrable (fun σ ↦ Real.exp 1e-7 * |T'.pl.Omega k σ|) volume s u :=
      ((continuous_abs.comp_continuousOn (hΩc.mono hIsu)).intervalIntegrable_of_Icc hsu).const_mul _
    calc (∫ σ in s..u, |T'.conjFactor k σ * T'.pl.Omega k σ|)
        ≤ ∫ σ in s..u, Real.exp 1e-7 * |T'.pl.Omega k σ| :=
          intervalIntegral.integral_mono_on hsu hhi hΩisu hpt
      _ = Real.exp 1e-7 * ∫ σ in s..u, |T'.pl.Omega k σ| := intervalIntegral.integral_const_mul _ _
      _ ≤ Real.exp 1e-7 * ∫ σ in (T.pl.t k)..w, |T'.pl.Omega k σ| := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          exact intervalIntegral.integral_mono_interval hs.1 hsu hu.2
              (Filter.Eventually.of_forall fun σ ↦ abs_nonneg _) hΩi
      _ ≤ Real.exp 1e-7 * (7.01 / T'.pl.psi0 (k + 1)) :=
        mul_le_mul_of_nonneg_left hlev (Real.exp_pos _).le
  rw [hsplit]
  exact add_le_add holdI hlevI

/-- The parent wave vector barely changes length over the step: `‖xi k u‖ ≤ exp 0.0093 ‖xi k v‖`. -/
private theorem growing_H2strict_ring_s_lit3_2_aux_leverQC
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hreg : T'.RunRegular k t₁) (AM : ℝ) (w : ℝ) (hw : w ∈ Icc (T.pl.t k) t₁)
    (hcar : ∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s)
    (hrec : ∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
      StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
      Tower.StageH2 T'.pl k u)
    (hman : T'.pl.manStart (k + 1) ≤ w → DressedManoeuvreRing T' k w t₁)
    (hwinF : ∀ u ∈ Icc (T.pl.t k) (min w (T'.pl.manStart (k + 1))), T'.pl.tauTilt k u = 0 ∧
      T'.pl.Omega k u = 0 ∧ T'.pl.xiN k u = (T'.pl.xiN k u 1) • e 1 ∧
        0 < T'.pl.xiN k u 1 ∧ 0 < inner ℝ (perp (T'.pl.xiN (k + 1) u)) (T'.pl.xiN k u) ∧
        -1 ≤ T'.pl.childZ k u ∧
        T'.pl.childZ k u ≤ 1 ∧ 0.993 ≤ T'.pl.khat k u ∧ T'.pl.khat k u ≤ 1.0001)
    (hres : ∀ u ∈ Ioc (T.pl.t k) w,
        ‖(T'.nbg (k + 1) u).D u - (T'.nbg k u).D u - fderiv ℝ (T'.pl.uL k u) 0‖ ≤ AM ∧
        ‖(T'.nbg k u).D u - T'.pl.Dlt k u‖ ≤ AM ∧
        (|Tower.tr2 ((T'.nbg k u).D u)| ≤ 1e-8 * T.pl.sigmaFlat (k - 1) ∧
          |Tower.tr2 ((T'.nbg (k + 1) u).D u)| ≤ 1e-8 * T.pl.sigmaFlat (k - 1)) ∧
        AM ≤ 1e-8 * T.pl.sigmaFlat (k - 1)) :
    ∀ u ∈ Icc (T.pl.t k) w, ∀ v ∈ Icc (T.pl.t k) w, ‖T'.pl.xi k u‖ ≤
      Real.exp 0.0093 * ‖T'.pl.xi k v‖ := by
  obtain ⟨-, hk, htk, htms, -, -, -, -, -, hlay, -, -, -, hσpos, -, -⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ w hD hrun hw
  have hσeq : T'.pl.sigmaFlat (k - 1) = T.pl.sigmaFlat (k - 1) := (hlay (k - 1) (by omega)).2.2.2.1
  have hσT : 0 < T.pl.sigmaFlat (k - 1) := by rw [← hσeq]; exact hσpos
  have hAf : 0 < T'.pl.Aflat k := (hlay k le_rfl).1
  have hN : 0 < T'.pl.N k := TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl k
  have hξ : ∀ u, ‖T'.pl.xi k u‖ = T'.pl.N k * ‖T'.pl.xiN k u‖ := fun u ↦ by
    simp only [Tower.TowerData.xi, norm_smul, Real.norm_of_nonneg hN.le]
  have hA : ∀ u, T'.pl.Agrad k u = |T'.pl.Theta k u| * (T'.pl.N k * ‖T'.pl.xiN k u‖) := fun u ↦ by
    unfold Tower.TowerData.Agrad; rw [hξ u]
  have ht0ms : T.pl.t k ≤ min w (T'.pl.manStart (k + 1)) := le_min hw.1 htms.le
  have hyband : ∀ u ∈ Icc (T.pl.t k) (min w (T'.pl.manStart (k + 1))),
      -1.4e-5 ≤ Real.log (T'.pl.xiN k u 1 / T'.pl.xiN k (T.pl.t k) 1) ∧
        Real.log (T'.pl.xiN k u 1 / T'.pl.xiN k (T.pl.t k) 1) ≤ 0.00634 := by
    have hδ : (0 : ℝ) ≤ 1e-8 * T.pl.sigmaFlat (k - 1) ∧ 1e-8 * T.pl.sigmaFlat (k - 1) ≤
        1e-8 * T.pl.sigmaFlat (k - 1) :=
      ⟨by have := hσT.le; positivity, le_rfl⟩
    exact (chainR_drive_window (hD := hD) (c := c) (T' := T') (t₁ := t₁)
        (hrun := hrun) (hreg := hreg)
      (ts := w) (hts := hw)
      (hjets := fun u hu ↦ (hrec u ⟨hu.1, hu.2.le⟩).2.2.1)
      (hcar := fun s hs ↦ hcar s ⟨hs.1, hs.2.le⟩) (hcond := (hcar w ⟨hw.1, le_rfl⟩).1.1)
      (δE := 1e-8 * T.pl.sigmaFlat (k - 1)) (hδE := hδ)
      (hEsep := fun u hu ↦ (hres u ⟨hu.1, hu.2.le⟩).1.trans (hres u ⟨hu.1, hu.2.le⟩).2.2.2)
      (hEk := fun u hu ↦ (hres u ⟨hu.1, hu.2.le⟩).2.1.trans (hres u ⟨hu.1, hu.2.le⟩).2.2.2)
      (hτk0 := fun u hu ↦ (hwinF u hu).1) (hΩk0 := fun u hu ↦ (hwinF u ⟨hu.1, hu.2.le⟩).2.1)
      (htr := fun u hu ↦ (hres u ⟨hu.1, hu.2.le⟩).2.2.1)).2.2
  have hnorm1 : ∀ u ∈ Icc (T.pl.t k) (min w (T'.pl.manStart (k + 1))), ‖T'.pl.xiN k u‖ =
      T'.pl.xiN k u 1 := by
    intro u hu
    obtain ⟨-, -, hvert, hpos, -⟩ := hwinF u hu
    have h1 : ‖T'.pl.xiN k u‖ = ‖(T'.pl.xiN k u 1) • (e 1 : R2)‖ := by rw [← hvert]
    have hne : ‖(e 1 : R2)‖ = 1 := by simp [e]
    rw [h1, norm_smul, Real.norm_of_nonneg hpos.le, hne, mul_one]
  have hwin : ∀ u ∈ Icc (T.pl.t k) (min w (T'.pl.manStart (k + 1))),
      0.999986 * ‖T'.pl.xiN k (T.pl.t k)‖ ≤ ‖T'.pl.xiN k u‖ ∧
      ‖T'.pl.xiN k u‖ ≤ 1.0063802 * ‖T'.pl.xiN k (T.pl.t k)‖ := by
    intro u hu
    have htkW : T.pl.t k ∈ Icc (T.pl.t k) (min w (T'.pl.manStart (k + 1))) := ⟨le_rfl, ht0ms⟩
    rw [hnorm1 u hu, hnorm1 _ htkW]
    obtain ⟨-, -, -, hyu, -⟩ := hwinF u hu
    obtain ⟨-, -, -, hy0, -⟩ := hwinF _ htkW
    obtain ⟨hl, hh⟩ := hyband u hu
    have hq : 0 < T'.pl.xiN k u 1 / T'.pl.xiN k (T.pl.t k) 1 := div_pos hyu hy0
    have hlo' : Real.exp (-1.4e-5) ≤ T'.pl.xiN k u 1 / T'.pl.xiN k (T.pl.t k) 1 := by
      rw [← Real.exp_log hq]; exact Real.exp_le_exp.2 hl
    have hhi' : T'.pl.xiN k u 1 / T'.pl.xiN k (T.pl.t k) 1 ≤ Real.exp 0.00634 := by
      rw [← Real.exp_log hq]; exact Real.exp_le_exp.2 hh
    have hwlo : (0.999986 : ℝ) ≤ Real.exp (-1.4e-5) := by
      have := Real.add_one_le_exp (-1.4e-5 : ℝ); linarith
    have hwhi : Real.exp (0.00634 : ℝ) ≤ 1.0063802 := by cega
    rw [le_div_iff₀ hy0] at hlo'
    rw [div_le_iff₀ hy0] at hhi'
    exact ⟨(mul_le_mul_of_nonneg_right hwlo hy0.le).trans hlo',
        hhi'.trans (mul_le_mul_of_nonneg_right hwhi hy0.le)⟩
  have hamp : ∀ u ∈ Icc (T.pl.t k) w, Real.exp (-2e-8) ≤
      T'.pl.Theta k u / T'.pl.Theta k (T.pl.t k) ∧
      T'.pl.Theta k u / T'.pl.Theta k (T.pl.t k) ≤ Real.exp 2e-8 := by
    intro u hu
    have h := (hcar u hu).1.2.2.2.2.1 k hk le_rfl u ⟨hu.1, le_rfl⟩
    rw [htk] at h; exact h
  have hΘtk : 0 < |T'.pl.Theta k (T.pl.t k)| := by
    rw [abs_pos]; intro h0
    have h := (hamp (T.pl.t k) ⟨le_rfl, hw.1⟩).1
    rw [h0, div_zero] at h
    exact absurd h (not_le.2 (Real.exp_pos _))
  have helo : (1 : ℝ) - 2e-8 ≤ Real.exp (-2e-8) := by
    have := Real.add_one_le_exp (-2e-8 : ℝ); linarith
  have hehi : Real.exp (2e-8 : ℝ) ≤ 1 + 3e-8 := by cega
  have hΘr : ∀ u ∈ Icc (T.pl.t k) w,
      (1 - 2e-8) * |T'.pl.Theta k (T.pl.t k)| ≤ |T'.pl.Theta k u| ∧ |T'.pl.Theta k u| ≤
        (1 + 3e-8) * |T'.pl.Theta k (T.pl.t k)| := by
    intro u hu
    obtain ⟨h1, h2⟩ := hamp u hu
    have hq : T'.pl.Theta k u = (T'.pl.Theta k u / T'.pl.Theta k (T.pl.t k)) *
        T'.pl.Theta k (T.pl.t k) := by
      rw [div_mul_cancel₀ _ (abs_pos.1 hΘtk)]
    rw [hq, abs_mul, abs_of_pos (lt_of_lt_of_le (Real.exp_pos _) h1)]
    exact ⟨mul_le_mul_of_nonneg_right (helo.trans h1) hΘtk.le,
        mul_le_mul_of_nonneg_right (h2.trans hehi) hΘtk.le⟩
  have hbound : ∀ u ∈ Icc (T.pl.t k) w,
      0.9986 * 0.999986 * (1 - 2e-8) / (1 + 3e-8) * ‖T'.pl.xiN k (T.pl.t k)‖ ≤ ‖T'.pl.xiN k u‖ ∧
        ‖T'.pl.xiN k u‖ ≤ 1.0014 * 1.0063802 * (1 + 3e-8) / (1 - 2e-8) *
          ‖T'.pl.xiN k (T.pl.t k)‖ := by
    intro u hu
    have hn0 := norm_nonneg (T'.pl.xiN k (T.pl.t k))
    rcases le_or_gt u (T'.pl.manStart (k + 1)) with hum | hum
    · obtain ⟨h1, h2⟩ := hwin u ⟨hu.1, le_min hu.2 hum⟩
      exact ⟨le_trans (mul_le_mul_of_nonneg_right (by norm_num) hn0) h1,
          h2.trans (mul_le_mul_of_nonneg_right (by norm_num) hn0)⟩
    · have hms : T'.pl.manStart (k + 1) ≤ w := hum.le.trans hu.2
      have hmsW : T'.pl.manStart (k + 1) ∈ Icc (T.pl.t k) (min w (T'.pl.manStart (k + 1))) :=
        ⟨htms.le, le_min hms le_rfl⟩
      obtain ⟨hms1, hms2⟩ := hwin _ hmsW
      have hAms : 0 < T'.pl.Agrad k (T'.pl.manStart (k + 1)) := by
        obtain ⟨h1, -⟩ :=
          (hcar w ⟨hw.1, le_rfl⟩).1.1.2.2.2.2.1 (T'.pl.manStart (k + 1)) ⟨htms.le, hms⟩
        rw [le_div_iff₀ hAf] at h1
        exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) hAf) h1
      obtain ⟨hz1, hz2⟩ := abs_le.1 ((hman hms).2.2.2.2.2.1 u ⟨hum.le, hu.2⟩)
      have hlo : 0.9986 * T'.pl.Agrad k (T'.pl.manStart (k + 1)) ≤ T'.pl.Agrad k u := by
        have := (le_div_iff₀ hAms).1
          (by linarith only [hz1] : (0.9986 : ℝ) ≤
               T'.pl.Agrad k u / T'.pl.Agrad k (T'.pl.manStart (k + 1)))
        linarith only [this]
      have hhi : T'.pl.Agrad k u ≤ 1.0014 * T'.pl.Agrad k (T'.pl.manStart (k + 1)) := by
        have := (div_le_iff₀ hAms).1
          (by linarith only [hz2] : T'.pl.Agrad k u /
               T'.pl.Agrad k (T'.pl.manStart (k + 1)) ≤ 1.0014)
        linarith only [this]
      rw [hA u, hA (T'.pl.manStart (k + 1))] at hlo hhi
      obtain ⟨hrw1, hrw2⟩ := hΘr u hu
      obtain ⟨hrm1, hrm2⟩ := hΘr _ ⟨htms.le, hms⟩
      set Θ0 := |T'.pl.Theta k (T.pl.t k)|
      set nw := ‖T'.pl.xiN k u‖
      set nm := ‖T'.pl.xiN k (T'.pl.manStart (k + 1))‖
      set n0 := ‖T'.pl.xiN k (T.pl.t k)‖
      set N := T'.pl.N k
      have hnw : 0 ≤ nw := norm_nonneg _
      have hNΘ : 0 < N * Θ0 := mul_pos hN hΘtk
      constructor
      · have h1 : (1 + 3e-8) * Θ0 * (N * nw) ≥
            0.9986 * ((1 - 2e-8) * Θ0 * (N * (0.999986 * n0))) := by
          calc (1 + 3e-8) * Θ0 * (N * nw) ≥ |T'.pl.Theta k u| * (N * nw) :=
                mul_le_mul_of_nonneg_right hrw2 (mul_nonneg hN.le hnw)
            _ ≥ 0.9986 * (|T'.pl.Theta k (T'.pl.manStart (k + 1))| * (N * nm)) := hlo
            _ ≥ 0.9986 * ((1 - 2e-8) * Θ0 * (N * (0.999986 * n0))) := by
                apply mul_le_mul_of_nonneg_left _ (by norm_num)
                exact mul_le_mul hrm1 (mul_le_mul_of_nonneg_left hms1 hN.le)
                    (by positivity) (abs_nonneg _)
        rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 1 + 3e-8)]
        have h2 : (N * Θ0) * (0.9986 * 0.999986 * (1 - 2e-8) * n0) ≤
            (N * Θ0) * (nw * (1 + 3e-8)) := by nlinarith only [h1]
        exact le_of_mul_le_mul_left h2 hNΘ
      · have h1 : (1 - 2e-8) * Θ0 * (N * nw) ≤
            1.0014 * ((1 + 3e-8) * Θ0 * (N * (1.0063802 * n0))) := by
          calc (1 - 2e-8) * Θ0 * (N * nw) ≤ |T'.pl.Theta k u| * (N * nw) :=
                mul_le_mul_of_nonneg_right hrw1 (mul_nonneg hN.le hnw)
            _ ≤ 1.0014 * (|T'.pl.Theta k (T'.pl.manStart (k + 1))| * (N * nm)) := hhi
            _ ≤ 1.0014 * ((1 + 3e-8) * Θ0 * (N * (1.0063802 * n0))) := by
                apply mul_le_mul_of_nonneg_left _ (by norm_num)
                exact mul_le_mul hrm2 (mul_le_mul_of_nonneg_left hms2 hN.le) (by positivity)
                    (by positivity)
        rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 1 - 2e-8)]
        have h2 : (N * Θ0) * (nw * (1 - 2e-8)) ≤
            (N * Θ0) * (1.0014 * 1.0063802 * (1 + 3e-8) * n0) := by nlinarith only [h1]
        exact le_of_mul_le_mul_left h2 hNΘ
  intro u hu v hv
  obtain ⟨-, hU⟩ := hbound u hu
  obtain ⟨hL, -⟩ := hbound v hv
  have he : (1.0014 * 1.0063802 * (1 + 3e-8) / (1 - 2e-8)) /
      (0.9986 * 0.999986 * (1 - 2e-8) / (1 + 3e-8)) ≤
      Real.exp 0.0093 := by cega
  have hn0 := norm_nonneg (T'.pl.xiN k (T.pl.t k))
  rw [hξ u, hξ v]
  calc T'.pl.N k * ‖T'.pl.xiN k u‖
      ≤ T'.pl.N k * (1.0014 * 1.0063802 * (1 + 3e-8) / (1 - 2e-8) * ‖T'.pl.xiN k (T.pl.t k)‖) :=
        mul_le_mul_of_nonneg_left hU hN.le
    _ = (1.0014 * 1.0063802 * (1 + 3e-8) / (1 - 2e-8)) /
        (0.9986 * 0.999986 * (1 - 2e-8) / (1 + 3e-8)) *
          (T'.pl.N k * (0.9986 * 0.999986 * (1 - 2e-8) / (1 + 3e-8) *
            ‖T'.pl.xiN k (T.pl.t k)‖)) := by ring
    _ ≤ Real.exp 0.0093 * (T'.pl.N k * ‖T'.pl.xiN k v‖) :=
        mul_le_mul he (mul_le_mul_of_nonneg_left hL hN.le)
          (mul_nonneg hN.le (mul_nonneg (by norm_num) hn0)) (Real.exp_pos _).le

/-- Propagator bound for the child on `[a, w]`: with the residuals and the total shear bounded by
`X7`, `‖Phi (k + 1) u s‖ ≤ exp (2·10⁻⁸) (1.034 + 1.07 (X7 + 2.002·10⁻³))`. -/
private theorem growing_H2strict_ring_s_root_1_aux_deformOn (T' : TowerData g κc Pr)
    (t₀ w AM εk ηS X7 : ℝ) (hlt : t₀ < w)
    (hflow : Layer.IsLinPropagator (fun u ↦ (T'.nbg (k + 1) w).D u) (Icc t₀ w) (T'.pl.Phi (k + 1)))
    (hAc : ContinuousOn (fun u ↦ (T'.nbg (k + 1) w).D u) (Icc t₀ w))
    (hpar : Tower.IsDualTransported (fun u ↦ (T'.nbg k w).D u) (Icc t₀ w) (T'.pl.xi k))
    (hres : ∀ u ∈ Ioc t₀ w, ‖(T'.nbg (k + 1) w).D u - (T'.nbg k w).D u -
      fderiv ℝ (T'.pl.uL k u) 0‖ ≤ AM ∧
      |Tower.tr2 ((T'.nbg (k + 1) w).D u)| ≤ 1e-8 * T.pl.sigmaFlat (k - 1))
    (hvel : ∀ u ∈ Icc t₀ w, ‖fderiv ℝ (T'.pl.uL k u) 0 - (T'.conjFactor k u * T'.pl.Omega k u) •
        ContinuousLinearMap.smulRight (innerSL ℝ (‖T'.pl.xi k u‖⁻¹ • T'.pl.xi k u))
          (perp (‖T'.pl.xi k u‖⁻¹ • T'.pl.xi k u))‖ ≤ εk)
    (hcls : ∀ u ∈ Ioc t₀ w, ‖(T'.nbg (k + 1) w).D u - Tower.classMGradient (deriv T'.pl.ψ u)
        (fun i ↦ T'.conjFactor i u * T'.pl.Omega i u) (fun i ↦
          Tower.unitVec (T'.pl.xi i u)) (k + 1)‖ ≤ ηS)
    (haC : ∀ i ≤ k, ContinuousOn (fun u ↦ T'.conjFactor i u * T'.pl.Omega i u) (Icc t₀ w))
    (hxiNe : ∀ i ≤ k, ∀ u ∈ Icc t₀ w, T'.pl.xi i u ≠ 0)
    (hrξ : ∀ u ∈ Icc t₀ w, ∀ v ∈ Icc t₀ w, ‖T'.pl.xi k u‖ ≤ Real.exp 0.0093 * ‖T'.pl.xi k v‖)
    (hH2 : ∀ s ∈ Icc t₀ w, ∀ u ∈ Icc t₀ w, ‖T'.pl.Phi (k + 1) u s‖ ≤ 10 / T'.pl.psi0 (k + 1))
    (hψ : 0 < T'.pl.psi0 (k + 1)) (hAM : 0 ≤ AM) (hεk : 0 ≤ εk) (hηS : 0 ≤ ηS)
          (hσ : 0 ≤ T.pl.sigmaFlat (k - 1))
    (hBUDlin : (εk + AM) * (w - t₀) ≤ 1.05e-3 * T'.pl.psi0 (k + 1))
    (hBUDjet : (ηS + 1e-8 * T.pl.sigmaFlat (k - 1)) * (w - t₀) ≤ 1.001e-3)
    (hBUDtr : 1e-8 * T.pl.sigmaFlat (k - 1) * (w - t₀) ≤ 2e-8)
    (hSTR : ∀ s ∈ Icc t₀ w, ∀ u ∈ Icc t₀ w, s ≤ u →
      (∫ σ in s..u, ∑ i ∈ Finset.range (k + 1), |T'.conjFactor i σ * T'.pl.Omega i σ|) ≤ X7) :
    ∀ a ∈ Ioc t₀ w, ∀ s ∈ Icc a w, ∀ u ∈ Icc a w,
      ‖T'.pl.Phi (k + 1) u s‖ ≤ Real.exp 2e-8 * (1.034 + 1.07 * (X7 + 2 * 1.001e-3)) := by
  intro a ha
  set J := Icc t₀ w
  set J' := Icc a w
  have hJ'J : J' ⊆ J := Icc_subset_Icc_left ha.1.le
  have hJ'I : ∀ u ∈ J', u ∈ Ioc t₀ w := fun u hu ↦ ⟨ha.1.trans_le hu.1, hu.2⟩
  set A : ℝ → (R2 →L[ℝ] R2) := fun u ↦ (T'.nbg (k + 1) w).D u
  set Dk : ℝ → (R2 →L[ℝ] R2) := fun u ↦ (T'.nbg k w).D u
  set Φ := T'.pl.Phi (k + 1)
  set ξ := T'.pl.xi k
  set ψ0 := T'.pl.psi0 (k + 1)
  set σ1 := T.pl.sigmaFlat (k - 1)
  have hflow' : Layer.IsLinPropagator A J' Φ :=
    ⟨fun s hs ↦ hflow.init s (hJ'J hs), fun s hs t ht ↦
      (hflow.eqn s (hJ'J hs) t (hJ'J ht)).mono hJ'J⟩
  have hAc' : ContinuousOn A J' := hAc.mono hJ'J
  have hpar' : Tower.IsDualTransported Dk J' ξ := fun t ht ↦ (hpar t (hJ'J ht)).mono hJ'J
  obtain ⟨θ, hθc, hθeq, hA0c, hA0tr, hflow0, hnorm0, -⟩ :=
    growing_H2strict_ring_s_asm_2_aux_traceGauge A Φ a w ha.2 hAc' hflow'
  have hθbd : ∀ u ∈ J', |θ u| ≤ 1e-8 * σ1 / 2 := by
    intro u hu
    rw [hθeq u hu, abs_div, abs_two]
    exact div_le_div_of_nonneg_right (hres u (hJ'I u hu)).2 (by norm_num)
  have hθint : ∀ s ∈ J', ∀ t ∈ J', s ≤ t → (∫ τ in s..t, |θ τ|) ≤ 1e-8 := by
    intro s hs t ht hst
    have h1 : (∫ τ in s..t, |θ τ|) ≤ ∫ τ in s..t, 1e-8 * σ1 / 2 := by
      refine intervalIntegral.integral_mono_on hst ?_ ?_ (fun τ hτ ↦
          hθbd τ ⟨hs.1.trans hτ.1, hτ.2.trans ht.2⟩)
      · exact (continuous_abs.comp hθc).intervalIntegrable _ _
      · exact intervalIntegrable_const
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    have h2 : (t - s) * (1e-8 * σ1 / 2) ≤ (w - t₀) * (1e-8 * σ1 / 2) :=
      mul_le_mul_of_nonneg_right (by linarith [hs.1, ht.2, ha.1]) (by positivity)
    nlinarith [hBUDtr]
  have hθabs : ∀ s ∈ J', ∀ t ∈ J', |∫ τ in s..t, θ τ| ≤ 1e-8 := by
    intro s hs t ht
    rcases le_total s t with hst | hts
    · exact (intervalIntegral.abs_integral_le_integral_abs hst).trans (hθint s hs t ht hst)
    · rw [intervalIntegral.integral_symm, abs_neg]
      exact (intervalIntegral.abs_integral_le_integral_abs hts).trans (hθint t ht s hs hts)
  set ξ₀ : ℝ → R2 := fun t ↦ Real.exp (∫ τ in a..t, θ τ) • ξ t with hξ₀
  set Nf : ℝ → (R2 →L[ℝ] R2) := fun u ↦ A u - Dk u with hNf
  have hparN : Tower.IsDualTransported (fun u ↦ (A u - θ u • (1 : R2 →L[ℝ] R2)) - Nf u) J' ξ₀ := by
    have h := growing_H2strict_ring_s_asm_2_aux_traceGauge_transfer Dk θ hθc a w ξ hpar'
    have hfe : (fun u ↦ (A u - θ u • (1 : R2 →L[ℝ] R2)) - Nf u) = fun u ↦
        Dk u - θ u • (1 : R2 →L[ℝ] R2) := by
      cas
    rw [hfe]; exact h
  have hξne : ∀ u ∈ J', ξ u ≠ 0 := fun u hu ↦ hxiNe k le_rfl u (hJ'J hu)
  have hξ₀ne : ∀ u ∈ J', ξ₀ u ≠ 0 := fun u hu ↦ smul_ne_zero (Real.exp_pos _).ne' (hξne u hu)
  have hξ₀norm : ∀ u ∈ J', ‖ξ₀ u‖ = Real.exp (∫ τ in a..u, θ τ) * ‖ξ u‖ := fun u _ ↦ by
    rw [hξ₀]; simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hN : ∀ u ∈ J', ‖ContinuousLinearMap.adjoint (Nf u) (ξ₀ u)‖ ≤ (εk + AM) * ‖ξ₀ u‖ := by
    intro u hu
    have hE := (hres u (hJ'I u hu)).1
    set E := A u - Dk u - fderiv ℝ (T'.pl.uL k u) 0 with hEdef
    have hNsplit : Nf u = fderiv ℝ (T'.pl.uL k u) 0 + E := by simp only [hNf, hEdef]; abel
    have hunit : Tower.unitVec (ξ₀ u) = ‖ξ u‖⁻¹ • ξ u := by
      rw [hξ₀]
      rw [BoussinesqBlowup.TowerEstimates.TowerData.logAgrad_hasDeriv_aux_unitVec_smul _
          (Real.exp_pos _) (ξ u)]
      simp only [Tower.unitVec, one_div]
    have hv := hvel u (hJ'J hu)
    rw [← hunit] at hv
    have h1 := Tower.child_records_aux_deform_aux_annih (fderiv ℝ (T'.pl.uL k u) 0)
        (T'.conjFactor k u * T'.pl.Omega k u) εk (ξ₀ u) hv
    have h2 : ‖ContinuousLinearMap.adjoint E (ξ₀ u)‖ ≤ AM * ‖ξ₀ u‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (by rw [LinearIsometryEquiv.norm_map]; exact mul_le_mul_of_nonneg_right hE (norm_nonneg _))
    rw [hNsplit, map_add, add_apply]
    calc ‖ContinuousLinearMap.adjoint (fderiv ℝ (T'.pl.uL k u) 0) (ξ₀ u) +
          ContinuousLinearMap.adjoint E (ξ₀ u)‖
        ≤ εk * ‖ξ₀ u‖ + AM * ‖ξ₀ u‖ := norm_add_le_of_le h1 h2
      _ = (εk + AM) * ‖ξ₀ u‖ := by ring
  have he93 : Real.exp 1e-8 * Real.exp 0.0093 ≤ Real.exp 0.01 := by cega
  have hr₀ : ∀ u ∈ J', ∀ v ∈ J', ‖ξ₀ u‖ ≤ Real.exp 0.01 * ‖ξ₀ v‖ := by
    intro u hu v hv
    rw [hξ₀norm u hu, hξ₀norm v hv]
    have hsplit : (∫ τ in a..u, θ τ) = (∫ τ in a..v, θ τ) + ∫ τ in v..u, θ τ :=
      (intervalIntegral.integral_add_adjacent_intervals (hθc.intervalIntegrable _ _)
        (hθc.intervalIntegrable _ _)).symm
    rw [hsplit, Real.exp_add]
    have h1 : Real.exp (∫ τ in v..u, θ τ) ≤ Real.exp 1e-8 :=
      Real.exp_le_exp.2 ((le_abs_self _).trans (hθabs v hv u hu))
    have h2 := hrξ u (hJ'J hu) v (hJ'J hv)
    have hpos : 0 ≤ Real.exp (∫ τ in a..v, θ τ) * ‖ξ v‖ := by positivity
    calc Real.exp (∫ τ in a..v, θ τ) * Real.exp (∫ τ in v..u, θ τ) * ‖ξ u‖
        ≤ Real.exp (∫ τ in a..v, θ τ) * Real.exp 1e-8 * (Real.exp 0.0093 * ‖ξ v‖) := by
          gcongr
      _ = (Real.exp 1e-8 * Real.exp 0.0093) * (Real.exp (∫ τ in a..v, θ τ) * ‖ξ v‖) := by ring
      _ ≤ Real.exp 0.01 * (Real.exp (∫ τ in a..v, θ τ) * ‖ξ v‖) :=
        mul_le_mul_of_nonneg_right he93 hpos
  set Φ₀ : ℝ → ℝ → (R2 →L[ℝ] R2) := fun t s ↦ Real.exp (-∫ τ in s..t, θ τ) • Φ t s with hΦ₀
  set B := Real.exp 1e-8 * (10 / ψ0)
  have hB0 : 0 ≤ B := by positivity
  have hweak₀ : ∀ s ∈ J', ∀ u ∈ J', ‖Φ₀ u s‖ ≤ B := by
    intro s hs u hu
    rw [hΦ₀]; simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (-∫ τ in s..u, θ τ) ≤ Real.exp 1e-8 :=
      Real.exp_le_exp.2 ((neg_le_abs _).trans (hθabs s hs u hu))
    exact mul_le_mul h1 (hH2 s (hJ'J hs) u (hJ'J hu)) (norm_nonneg _) (Real.exp_pos _).le
  have he8 : Real.exp (1e-8 : ℝ) ≤ 1.0000001 := by cega
  have hlin : B * ((εk + AM) * (w - a)) ≤ 0.011 := by
    have h1 : (εk + AM) * (w - a) ≤ 1.05e-3 * ψ0 := by
      have : (εk + AM) * (w - a) ≤ (εk + AM) * (w - t₀) :=
        mul_le_mul_of_nonneg_left (by linarith [ha.1]) (by positivity)
      exact this.trans hBUDlin
    calc B * ((εk + AM) * (w - a)) ≤
          Real.exp 1e-8 * (10 / ψ0) * (1.05e-3 * ψ0) := mul_le_mul_of_nonneg_left h1 hB0
      _ = Real.exp 1e-8 * 0.0105 := by field_simp; ring
      _ ≤ 0.011 := by nlinarith [he8]
  set ηc : ℝ := ηS + 1e-8 * σ1 with hηc
  have hηc0 : 0 ≤ ηc := by positivity
  have hDM₀ : ∀ u ∈ J', ‖(A u - θ u • (1 : R2 →L[ℝ] R2)) - Tower.classMGradient (deriv T'.pl.ψ u)
      (fun i ↦ T'.conjFactor i u * T'.pl.Omega i u) (fun i ↦
        Tower.unitVec (T'.pl.xi i u)) (k + 1)‖ ≤
        ηc := by
    intro u hu
    have h1 := hcls u (hJ'I u hu)
    have h2 : ‖θ u • (1 : R2 →L[ℝ] R2)‖ ≤ 1e-8 * σ1 := by
      rw [norm_smul, Real.norm_eq_abs]
      have hone : ‖(1 : R2 →L[ℝ] R2)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      calc |θ u| * ‖(1 : R2 →L[ℝ] R2)‖ ≤
            (1e-8 * σ1 / 2) * 1 := mul_le_mul (hθbd u hu) hone (norm_nonneg _) (by positivity)
        _ ≤ 1e-8 * σ1 := by linarith [hσ]
    calc ‖(A u - θ u • (1 : R2 →L[ℝ] R2)) - Tower.classMGradient (deriv T'.pl.ψ u)
          (fun i ↦ T'.conjFactor i u * T'.pl.Omega i u) (fun i ↦
            Tower.unitVec (T'.pl.xi i u)) (k + 1)‖
        = ‖(A u - Tower.classMGradient (deriv T'.pl.ψ u)
          (fun i ↦ T'.conjFactor i u * T'.pl.Omega i u) (fun i ↦
            Tower.unitVec (T'.pl.xi i u)) (k + 1))
            - θ u • (1 : R2 →L[ℝ] R2)‖ := by
            rw [sub_right_comm]
      _ ≤ ηS + 1e-8 * σ1 := norm_sub_le_of_le h1 h2
  have hcore := growing_H2strict_ring_s_root_1_aux_core (fun u ↦ A u - θ u • (1 : R2 →L[ℝ] R2)) Φ₀
      ξ₀ Nf a w (εk + AM) B ha.2
    hflow0 hA0c hA0tr hparN hN (by positivity) hB0 hr₀ hξ₀ne hweak₀ hlin (k + 1)
      (fun u ↦ deriv T'.pl.ψ u)
    (fun i u ↦ T'.conjFactor i u * T'.pl.Omega i u) (fun i u ↦ T'.pl.xi i u)
    (fun i hi ↦ (haC i (by omega)).mono hJ'J) (fun i hi u hu ↦ hxiNe i (by omega) u (hJ'J hu))
    (fun _ ↦ ηc) continuousOn_const hDM₀
  have hI : ∀ s ∈ J', ∀ u ∈ J', s ≤ u → (∫ σ in s..u, (fun _ ↦ ηc) σ) ≤ 1.001e-3 := by
    intro s hs u hu _
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have h1 : (u - s) * ηc ≤ (w - t₀) * ηc :=
      mul_le_mul_of_nonneg_right (by linarith [hs.1, hu.2, ha.1]) hηc0
    rw [hηc] at h1 ⊢; nlinarith [hBUDjet]
  have hbound : ∀ s ∈ J', ∀ u ∈ J', s ≤ u →
      ‖Φ₀ u s‖ ≤ 1.034 + 1.07 * (X7 + 2 * 1.001e-3) ∧
      ‖Φ₀ s u‖ ≤ 1.034 + 1.07 * (X7 + 2 * 1.001e-3) := by
    intro s hs u hu hsu
    obtain ⟨h1, h2⟩ := hcore s hs u hu hsu
    have hS := hSTR s (hJ'J hs) u (hJ'J hu) hsu
    have hIu := hI s hs u hu hsu
    have hmono : 1.034 + 1.07 *
        ((∫ σ in s..u, ∑ i ∈ Finset.range (k + 1), |T'.conjFactor i σ * T'.pl.Omega i σ|) +
        2 * ∫ σ in s..u, (fun _ ↦ ηc) σ) ≤ 1.034 + 1.07 * (X7 + 2 * 1.001e-3) := by nlinarith
    exact ⟨h1.trans hmono, h2.trans hmono⟩
  have he82 : Real.exp (1e-8 : ℝ) ≤ Real.exp 2e-8 := Real.exp_le_exp.2 (by norm_num)
  intro s hs u hu
  rcases le_total s u with hsu | hus
  · have h := (hnorm0 s hs u hu hsu).1
    have hg : Real.exp (∫ τ in s..u, |θ τ|) ≤ Real.exp 2e-8 :=
      (Real.exp_le_exp.2 (hθint s hs u hu hsu)).trans he82
    exact h.trans (mul_le_mul hg (hbound s hs u hu hsu).1 (norm_nonneg _) (Real.exp_pos _).le)
  · have h := (hnorm0 u hu s hs hus).2
    have hg : Real.exp (∫ τ in u..s, |θ τ|) ≤ Real.exp 2e-8 :=
      (Real.exp_le_exp.2 (hθint u hu s hs hus)).trans he82
    exact h.trans (mul_le_mul hg (hbound u hu s hs hus).2 (norm_nonneg _) (Real.exp_pos _).le)

section H2StrictCell
variable (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
    (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
  (c : Tower.ControlMember Tower.flatScheme)
  (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hreg : T'.RunRegular k t₁)
  (hlam : NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
    Real.log ((T'.pl.P (k + 1)).N) ∧
    T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
    Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
    T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β) ∧
    5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N))
  (hpa : κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ aPrevNext ∧
    aPrevNext ≤ κc * (Real.exp 0.123 * T.pl.Aflat k))
  (LO : ℝ) (hLO : LO ≤ 4)
  (hera : t₁ - T.pl.t k ≤ T.pl.varsigma k)
  (AM : ℝ)
    (hAM_def : AM = T'.gaugeL Cn k * (T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k) +
    T'.gaugeL Cn (k + 1) * (T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) *
      T'.gaugeL Cn (k + 1)))
  (w : ℝ) (hw : w ∈ Icc (T.pl.t k) t₁) (hlt : T.pl.t k < w)
  (hcar : ∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s)
  (hrec : ∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
    StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
    Tower.StageH2 T'.pl k u)
  (hman : T'.pl.manStart (k + 1) ≤ w → DressedManoeuvreRing T' k w t₁)
  (hentry : T'.pl.manStart (k + 1) ≤ w →
    (0 < T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ∧
      0 ≤ T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) ∧
      |T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1) (T'.pl.manStart (k + 1))
          - Real.sqrt 2| ≤ 1 / 50 ∧
      T'.pl.psi0 (k + 1) ≤ 1 / 100 ∧ T'.pl.Agrad k (T'.pl.manStart (k + 1)) ≤
          Real.exp 0.0064 * T.pl.Aflat k ∧
      T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
          (T'.pl.manStart (k + 1)) ∈ Icc (0 : ℝ) (3 / 2)) ∧
    (w - T'.pl.manStart (k + 1)) * (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k) ≤ 3.8)
  (hcap : ∀ u ∈ Icc (T.pl.t k) w, T'.pl.manStart (k + 1) ≤ u → T'.pl.childC k u ≤ 7)
  (hwinF : ∀ u ∈ Icc (T.pl.t k) (min w (T'.pl.manStart (k + 1))), T'.pl.tauTilt k u = 0 ∧
          T'.pl.Omega k u = 0 ∧ T'.pl.xiN k u = (T'.pl.xiN k u 1) • e 1 ∧
    0 < T'.pl.xiN k u 1 ∧ 0 < inner ℝ (perp (T'.pl.xiN (k + 1) u)) (T'.pl.xiN k u) ∧
          -1 ≤ T'.pl.childZ k u ∧
    T'.pl.childZ k u ≤ 1 ∧ 0.993 ≤ T'.pl.khat k u ∧ T'.pl.khat k u ≤ 1.0001)
  (hres : ∀ u ∈ Ioc (T.pl.t k) w,
    ‖(T'.nbg (k + 1) u).D u - (T'.nbg k u).D u - fderiv ℝ (T'.pl.uL k u) 0‖ ≤ AM ∧
    ‖(T'.nbg k u).D u - T'.pl.Dlt k u‖ ≤ AM ∧
    (|Tower.tr2 ((T'.nbg k u).D u)| ≤ 1e-8 * T.pl.sigmaFlat (k - 1) ∧
          |Tower.tr2 ((T'.nbg (k + 1) u).D u)| ≤ 1e-8 * T.pl.sigmaFlat (k - 1)) ∧
    AM ≤ 1e-8 * T.pl.sigmaFlat (k - 1))
  (hold : ∀ u ∈ Icc (T.pl.t k) w,
          (∑ j ∈ Finset.range k, |T'.conjFactor j u * T'.pl.Omega j u|) * (w - T.pl.t k) ≤ LO)
  (hrecs : StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k w ∧
          T'.LnodeGrow Cd (k + 1) (T'.pl.tIn (k + 1)) w ∧
    TowerEstimates.TowerData.ClassFacts T'.pl k w ∧
          (∀ m, 1 ≤ m → m ≤ k → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cn m w))
include hD hrun hreg hlam hpa hLO hera hAM_def hw hlt hcar hrec hman hentry hcap hwinF
    hres hold hrecs

/-- Strict deformation bound for the child: `‖Phi (k + 1) u w‖` and `‖Phi (k + 1) w u‖` are below
`10 / psi0 (k + 1)` on its life. -/
private theorem growing_H2strict_ring_s_root_1_cell_deform :
    ∀ u ∈ Icc (T'.pl.tIn (k + 1)) w, ‖T'.pl.Phi (k + 1) u w‖ < 10 / T'.pl.psi0 (k + 1) ∧
    ‖T'.pl.Phi (k + 1) w u‖ < 10 / T'.pl.psi0 (k + 1) := by
  have hLO0 : 0 ≤ LO := (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (sub_pos.mpr hlt).le).trans (hold w ⟨hlt.le, le_rfl⟩)
  obtain ⟨_, hk, _, _, -, -, htIn1, htInk, htkm1, hlay, -, -, hψ0, hσpos, -, -⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ w hD hrun hw
  have htInk' : T'.pl.tIn k ≤ T.pl.t k := by rw [htInk]; exact htkm1.le
  have hσeq : T'.pl.sigmaFlat (k - 1) = T.pl.sigmaFlat (k - 1) := (hlay (k - 1) (by omega)).2.2.2.1
  have hσ1 : 0 ≤ T.pl.sigmaFlat (k - 1) := by rw [← hσeq]; exact hσpos.le
  obtain ⟨hflow, hAc, hjc⟩ :=
    growing_H2strict_ring_s_lit3_2_aux_flow K hK χ₀ hχ η b T k βnext Λnext aPrevNext c T' t₁
        hrun hreg w hw hlt
  have hpar := growing_H2strict_ring_s_root_1_aux_xiDual K hK χ₀ hχ η b T k βnext Λnext aPrevNext c
      T' t₁ hrun hreg hk htInk' w hw hlt
  have hresW := growing_H2strict_ring_s_root_1_aux_residW (T := T) (k := k) T' AM w hres
  have hcls := growing_H2strict_ring_s_asm_2_aux_classForm (T := T) (k := k)
      (Cε := Cε) T' AM w htInk' hres (fun u hu ↦ (hrec u hu).2.2.1)
  obtain ⟨haC, hxiNe, -⟩ :=
    growing_H2strict_ring_s_lit3_2_aux_ampReg K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext
        Λnext aPrevNext
    hD c T' t₁ hrun hreg w hw hcar
  have hvel : ∀ u ∈ Icc (T.pl.t k) w, ‖fderiv ℝ (T'.pl.uL k u) 0 -
      (T'.conjFactor k u * T'.pl.Omega k u) •
      ContinuousLinearMap.smulRight (innerSL ℝ (‖T'.pl.xi k u‖⁻¹ • T'.pl.xi k u))
        (perp (‖T'.pl.xi k u‖⁻¹ • T'.pl.xi k u))‖ ≤
      T'.epsJRing Cε k * T'.pl.sigmaFlat k := fun u hu ↦ ((hrec u hu).2.2.1 k le_rfl).vel
  have hH2 : ∀ s ∈ Icc (T.pl.t k) w, ∀ u ∈ Icc (T.pl.t k) w, ‖T'.pl.Phi (k + 1) u s‖ ≤
      10 / T'.pl.psi0 (k + 1) := by
    have h := ((hcar w ⟨hw.1, le_rfl⟩).2.2.2.2.2.2.2.2.1 hlt).1
    rw [htIn1] at h; exact h
  have hψ : 0 < T'.pl.psi0 (k + 1) ∧ T'.pl.psi0 (k + 1) ≤ 1 / 100 :=
    growing_H2strict_ring_s_for_3_aux_psi0 K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext
      Λnext aPrevNext hD c T' t₁ hrun hlam hpa
  have hjet := growing_H2strict_ring_s_for_3_aux_jet K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k
      βnext Λnext aPrevNext hD c T' t₁ hrun hera w hw
  have hlinB : T'.epsJRing Cε k * T'.pl.sigmaFlat k * (w - T.pl.t k) ≤ 1e-3 * T'.pl.psi0 (k + 1) :=
    growing_H2strict_ring_s_for_3_aux_lin K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext
      Λnext aPrevNext hD c T' t₁ hrun hpa hera w hw
  have hAMB : AM * (w - T.pl.t k) ≤ 5e-5 * T'.pl.psi0 (k + 1) :=
    growing_H2strict_ring_s_nr_1_aux_AMsmall (hD := hD) (c := c) (T' := T')
      (t₁ := t₁) (hrun := hrun)
      (hlam := hlam) (hpa := hpa) (hera := hera) (AM := AM) (hAM_def := hAM_def) (w := w) (hw := hw)
  have hsig1 : T.pl.sigmaFlat (k - 1) * (w - T.pl.t k) ≤ 1.2 :=
    growing_H2strict_ring_s_for_3_aux_sig1 (hD := hD) (t₁ := t₁) (hera := hera) (w := w) (hw := hw)
  have hrξ : ∀ u ∈ Icc (T.pl.t k) w, ∀ v ∈ Icc (T.pl.t k) w, ‖T'.pl.xi k u‖ ≤
      Real.exp 0.0093 * ‖T'.pl.xi k v‖ :=
    growing_H2strict_ring_s_lit3_2_aux_leverQC K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext
      Λnext aPrevNext hD c T' t₁ hrun hreg
      AM w hw hcar hrec hman hwinF hres
  have hSTR : ∀ s ∈ Icc (T.pl.t k) w, ∀ u ∈ Icc (T.pl.t k) w, s ≤ u →
      (∫ σ in s..u, ∑ i ∈ Finset.range (k + 1), |T'.conjFactor i σ * T'.pl.Omega i σ|) ≤
        LO + Real.exp 1e-7 * (7.01 / T'.pl.psi0 (k + 1)) := fun s hs u hu hsu ↦
    growing_H2strict_ring_s_nr_1_aux_strainSum K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext
      Λnext aPrevNext hD c T' t₁ hrun hreg
      LO w hw hlt hcar hrec hman hentry hcap hwinF hold hrecs s hs u hu hsu
  have hAMle : AM ≤ 1e-8 * T.pl.sigmaFlat (k - 1) := (hres w ⟨hlt, le_rfl⟩).2.2.2
  have hAM0 : 0 ≤ AM := (norm_nonneg _).trans (hres w ⟨hlt, le_rfl⟩).1
  have hεk0 : 0 ≤ T'.epsJRing Cε k * T'.pl.sigmaFlat k :=
    (norm_nonneg _).trans (hvel w ⟨hw.1, le_rfl⟩)
  have hηS0 : 0 ≤ (∑ i ∈ Finset.range (k + 1), T'.epsJRing Cε i * T'.pl.sigmaFlat i) + 2 * AM :=
    (norm_nonneg _).trans (hcls w ⟨hlt, le_rfl⟩)
  have hwt : 0 ≤ w - T.pl.t k := by linarith
  have hBUDlin : (T'.epsJRing Cε k * T'.pl.sigmaFlat k + AM) * (w - T.pl.t k) ≤
      1.05e-3 * T'.pl.psi0 (k + 1) := by
    linarith
  have hs8 : 1e-8 * T.pl.sigmaFlat (k - 1) * (w - T.pl.t k) ≤ 1.2e-8 := by linarith
  have hBUDtr : 1e-8 * T.pl.sigmaFlat (k - 1) * (w - T.pl.t k) ≤ 2e-8 := by linarith [hs8]
  have hAT : AM * (w - T.pl.t k) ≤ 1e-8 * T.pl.sigmaFlat (k - 1) * (w - T.pl.t k) :=
    mul_le_mul_of_nonneg_right hAMle hwt
  have hBUDjet : ((∑ i ∈ Finset.range (k + 1), T'.epsJRing Cε i * T'.pl.sigmaFlat i) + 2 * AM +
      1e-8 * T.pl.sigmaFlat (k - 1)) *
      (w - T.pl.t k) ≤ 1.001e-3 := by linarith
  have hdef := growing_H2strict_ring_s_root_1_aux_deformOn (T := T)
      (k := k) T' (T.pl.t k) w AM (T'.epsJRing Cε k * T'.pl.sigmaFlat k)
    ((∑ i ∈ Finset.range (k + 1), T'.epsJRing Cε i * T'.pl.sigmaFlat i) + 2 * AM)
      (LO + Real.exp 1e-7 * (7.01 / T'.pl.psi0 (k + 1)))
    hlt hflow hAc hpar (fun u hu ↦ ⟨(hresW u hu).1, (hresW u hu).2.2⟩) hvel hcls haC hxiNe hrξ hH2
      hψ.1 hAM0 hεk0 hηS0 hσ1
    hBUDlin hBUDjet hBUDtr hSTR
  set Kb :=
    Real.exp 2e-8 * (1.034 + 1.07 *
        (LO + Real.exp 1e-7 * (7.01 / T'.pl.psi0 (k + 1)) + 2 * 1.001e-3))
  have hKlt : Kb < 10 / T'.pl.psi0 (k + 1) := by
    obtain ⟨hψp, hψle⟩ := hψ
    have he1 : Real.exp (1e-7 : ℝ) ≤ 1.000001 := by cega
    have he2 : Real.exp (2e-8 : ℝ) ≤ 1.0000001 := by cega
    set q := 1 / T'.pl.psi0 (k + 1) with hq
    have hinv : 100 ≤ q := by rw [hq, le_div_iff₀ hψp]; linarith
    have h7eq : Real.exp 1e-7 * (7.01 / T'.pl.psi0 (k + 1)) = Real.exp 1e-7 * (7.01 * q) := by
      rw [hq, ← div_eq_mul_one_div]
    have h7 : Real.exp 1e-7 * (7.01 / T'.pl.psi0 (k + 1)) ≤ 7.0100071 * q := by
      rw [h7eq]
      have := mul_le_mul_of_nonneg_right he1 (show 0 ≤ 7.01 * q by positivity)
      linarith
    have hin : 1.034 + 1.07 * (LO + Real.exp 1e-7 * (7.01 / T'.pl.psi0 (k + 1)) + 2 * 1.001e-3) ≤
        5.3162 + 7.5008 * q := by
      linarith
    have hpos : 0 ≤ 1.034 + 1.07 *
        (LO + Real.exp 1e-7 * (7.01 / T'.pl.psi0 (k + 1)) + 2 * 1.001e-3) := by positivity
    have h10 : 10 / T'.pl.psi0 (k + 1) = 10 * q := by rw [hq, ← div_eq_mul_one_div]
    calc Kb ≤ 1.0000001 * (5.3162 + 7.5008 * q) := mul_le_mul he2 hin hpos (by norm_num)
      _ < 10 / T'.pl.psi0 (k + 1) := by rw [h10]; linarith [hinv]
  have hcont1 : ContinuousOn (fun r ↦ ‖T'.pl.Phi (k + 1) r w‖) (Icc (T.pl.t k) w) := by
    refine continuous_norm.comp_continuousOn
        (hjc.comp (continuousOn_id.prodMk continuousOn_const) ?_)
    intro r hr; exact ⟨hr, ⟨hw.1, le_rfl⟩⟩
  have hcont2 : ContinuousOn (fun r ↦ ‖T'.pl.Phi (k + 1) w r‖) (Icc (T.pl.t k) w) := by
    refine continuous_norm.comp_continuousOn
        (hjc.comp (continuousOn_const.prodMk continuousOn_id) ?_)
    intro r hr; exact ⟨⟨hw.1, le_rfl⟩, hr⟩
  have hIoc : ∀ u ∈ Ioc (T.pl.t k) w, ‖T'.pl.Phi (k + 1) u w‖ ≤ Kb ∧ ‖T'.pl.Phi (k + 1) w u‖ ≤
      Kb := fun u hu ↦
    ⟨hdef u hu w ⟨hu.2, le_rfl⟩ u ⟨le_rfl, hu.2⟩, hdef u hu u ⟨le_rfl, hu.2⟩ w ⟨hu.2, le_rfl⟩⟩
  have hge : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc (T.pl.t k) w) → (∀ u ∈ Ioc (T.pl.t k) w, f u ≤ Kb) →
      f (T.pl.t k) ≤ Kb := by
    intro f hf h
    have : (𝓝[Ioc (T.pl.t k) w] (T.pl.t k)).NeBot := left_nhdsWithin_Ioc_neBot hlt
    have hcw : ContinuousWithinAt f (Ioc (T.pl.t k) w) (T.pl.t k) :=
      (hf (T.pl.t k) ⟨le_rfl, hlt.le⟩).mono Ioc_subset_Icc_self
    exact le_of_tendsto hcw (eventually_nhdsWithin_of_forall h)
  intro u hu
  rw [htIn1] at hu
  rcases eq_or_lt_of_le hu.1 with h0 | h0
  · subst h0
    exact ⟨(hge hcont1 fun u hu ↦ (hIoc u hu).1).trans_lt hKlt,
        (hge hcont2 fun u hu ↦ (hIoc u hu).2).trans_lt hKlt⟩
  · exact ⟨(hIoc u ⟨h0, hu.2⟩).1.trans_lt hKlt, (hIoc u ⟨h0, hu.2⟩).2.trans_lt hKlt⟩

omit hD hrun hreg hlam hpa hLO hera hAM_def hlt hcar hrec hentry hcap hres hold hrecs in
/-- Strict lower bound on the child wave vector: `2^(-1/2) N (k + 1) < ‖xi (k + 1) w‖`. -/
private theorem growing_H2strict_ring_s_root_1_cell_stretchLower :
    (2 : ℝ) ^ (-(1 / 2 : ℝ)) * T'.pl.N (k + 1) < ‖T'.pl.xi (k + 1) w‖ := by
  have hNpos : 0 < T'.pl.N (k + 1) := TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl (k + 1)
  have hξN : ‖T'.pl.xi (k + 1) w‖ = T'.pl.N (k + 1) * ‖T'.pl.xiN (k + 1) w‖ := by
    simp only [Tower.TowerData.xi, norm_smul, Real.norm_of_nonneg hNpos.le]
  have hK : T'.pl.khat k w ≤ ‖T'.pl.xiN (k + 1) w‖ := by
    have h1 : ‖(‖T'.pl.xiN k w‖)⁻¹ • T'.pl.xiN k w‖ ≤ 1 := by
      rw [norm_smul, norm_inv, norm_norm]
      by_cases h0 : ‖T'.pl.xiN k w‖ = 0
      · rw [h0]; simp
      · rw [inv_mul_cancel₀ h0]
    unfold Tower.TowerData.khat
    calc inner ℝ (perp (T'.pl.xiN (k + 1) w)) ((‖T'.pl.xiN k w‖)⁻¹ • T'.pl.xiN k w)
        ≤ ‖perp (T'.pl.xiN (k + 1) w)‖ * ‖(‖T'.pl.xiN k w‖)⁻¹ • T'.pl.xiN k w‖ :=
          real_inner_le_norm _ _
      _ ≤ ‖perp (T'.pl.xiN (k + 1) w)‖ * 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = ‖T'.pl.xiN (k + 1) w‖ := by rw [mul_one, Tower.frame2D_facts_aux_norm_perp]
  have hlow : 0.991 ≤ T'.pl.khat k w := by
    rcases le_total (T'.pl.manStart (k + 1)) w with hms | hms
    · exact ((hman hms).2.2.2.2.2.2.1 w ⟨hms, le_rfl⟩).1
    · have hu : w ∈ Icc (T.pl.t k) (min w (T'.pl.manStart (k + 1))) := ⟨hw.1, le_min le_rfl hms⟩
      linarith [(hwinF w hu).2.2.2.2.2.2.2.1]
  have h2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 0.72 := by cega
  rw [hξN]
  calc (2 : ℝ) ^ (-(1 / 2 : ℝ)) * T'.pl.N (k + 1) < 0.991 * T'.pl.N (k + 1) :=
        mul_lt_mul_of_pos_right (by linarith) hNpos
    _ ≤ ‖T'.pl.xiN (k + 1) w‖ * T'.pl.N (k + 1) :=
      mul_le_mul_of_nonneg_right (hlow.trans hK) hNpos.le
    _ = T'.pl.N (k + 1) * ‖T'.pl.xiN (k + 1) w‖ := mul_comm _ _

omit hLO hera hAM_def hlt hrec hres hold hrecs in
/-- Strict upper bound on the child wave vector: `‖xi (k + 1) w‖ < 6.5 N (k + 1) / psi0 (k + 1)`. -/
private theorem growing_H2strict_ring_s_root_1_cell_stretchUpper :
    ‖T'.pl.xi (k + 1) w‖ < 6.5 * T'.pl.N (k + 1) / T'.pl.psi0 (k + 1) := by
  obtain ⟨hκ, hk, _, ht0D, -, -, _, -, -, hlay, -, -, hψ0, _, -, -⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ w hD hrun hw
  have hSR : T.StateRed Cn k := hD.state.1
  have hψpin : T'.pl.psi0 (k + 1) = T.pl.steerSched (k + 1) * aPrevNext ^ (-(1 / 3 : ℝ)) := by
    change (T'.pl.P (k + 1)).psi0 = _
    unfold LayerParams.psi0
    rw [hrun.2.2.1, hrun.2.2.2.2.2.2.2.1]
  have hψ100 : T'.pl.psi0 (k + 1) ≤ 1 / 100 :=
    (psi0_next_facts (hD := hD) (T' := T') (hlam := hlam) (hpa := hpa)
      (hCr := hD.cg) (hψpin := hψpin)).2.1
  have hψ8 : T'.pl.psi0 (k + 1) ≤ 1 / 800 :=
    (psi0_sq_facts (hD := hD) (T' := T') (hlam := hlam) (hpa := hpa)
      (hCr := hD.cg) (hψpin := hψpin)).2.1
  have hNpos : 0 < T'.pl.N (k + 1) := TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl (k + 1)
  have hCK : |T'.pl.childC k w| ≤ 63 / 10 ∧ 0.99 ≤ T'.pl.khat k w ∧ T'.pl.khat k w ≤ 1.002 := by
    rcases le_or_gt (T'.pl.manStart (k + 1)) w with hms | hms
    · obtain ⟨⟨hΘ₀, -, -, hψ1, hAms, hwbox⟩, hel⟩ := hentry hms
      have hdm := hman hms
      have hkh := hdm.2.2.2.2.2.2.1 w ⟨hms, le_rfl⟩
      have hAflat : 0 < T'.pl.Aflat k := (hlay k le_rfl).1
      have hAwin :=
        Tower.stepFacts_suppliers_aux_sc_window (hcar (T'.pl.manStart (k + 1)) ⟨ht0D.le, hms⟩).1.1
            (T'.pl.manStart (k + 1)) ⟨ht0D.le, le_rfl⟩
      have hAms_pos : 0 < T'.pl.Agrad k (T'.pl.manStart (k + 1)) := by
        by_contra h; push Not at h
        have : T'.pl.Agrad k (T'.pl.manStart (k + 1)) / T'.pl.Aflat k ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg h hAflat.le
        linarith [hAwin.1, Real.exp_pos (-(1e-6 : ℝ))]
      have hκA : 0 < κc * T'.pl.Agrad k (T'.pl.manStart (k + 1)) := mul_pos hκ hAms_pos
      have hϖ : 0 < T'.pl.varpiS k := mul_pos hψ0 (Real.sqrt_pos.2 hκA)
      have hAfk : T'.pl.Aflat k = T.pl.Aflat k := (hlay k le_rfl).2.1
      have hσk_pos : 0 < T'.pl.sigmaFlat k := Real.sqrt_pos.2 (mul_pos hκ hAflat)
      have hσm_le : Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) ≤
          Real.exp 0.0032 * T'.pl.sigmaFlat k := by
        have h1 : κc * T'.pl.Agrad k (T'.pl.manStart (k + 1)) ≤
            Real.exp 0.0064 * (κc * T'.pl.Aflat k) := by rw [hAfk]; nlinarith [hAms]
        calc Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) ≤
              Real.sqrt (Real.exp 0.0064 * (κc * T'.pl.Aflat k)) := Real.sqrt_le_sqrt h1
          _ = Real.sqrt (Real.exp 0.0064) * T'.pl.sigmaFlat k := by
            rw [Real.sqrt_mul (Real.exp_pos _).le]; rfl
          _ = Real.exp 0.0032 * T'.pl.sigmaFlat k := by
            rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; norm_num
      have hU38 : T'.pl.slow k w ≤ 382 / 100 := by
        have hslow_eq : T'.pl.slow k w =
            T'.pl.psi0 (k + 1) * Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) *
            (w - T'.pl.manStart (k + 1)) := rfl
        rw [hslow_eq]
        have hdt : 0 ≤ w - T'.pl.manStart (k + 1) := by linarith
        have he : Real.exp 0.0032 ≤ 1.0033 := by cega
        have h1 : T'.pl.psi0 (k + 1) * Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) *
            (w - T'.pl.manStart (k + 1)) ≤
            T'.pl.psi0 (k + 1) * (Real.exp 0.0032 * T'.pl.sigmaFlat k) *
              (w - T'.pl.manStart (k + 1)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσm_le hψ0.le) hdt
        have h2 : T'.pl.psi0 (k + 1) * (Real.exp 0.0032 * T'.pl.sigmaFlat k) *
            (w - T'.pl.manStart (k + 1)) =
            Real.exp 0.0032 * ((w - T'.pl.manStart (k + 1)) *
              (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k)) := by ring
        rw [h2] at h1
        have h3 : Real.exp 0.0032 *
            ((w - T'.pl.manStart (k + 1)) * (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k)) ≤
            1.0033 * 3.8 :=
          mul_le_mul he hel (by positivity) (by norm_num)
        linarith
      have hbox' : IsBoxPoint (T'.pl.psi0 (k + 1)) (Tower.TowerData.entryXOf (k + 1))
          (T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)))
          (T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
            (T'.pl.manStart (k + 1))) := by
        refine ⟨⟨hψ0, hψ1, ?_, hwbox, InBox.cell_of_le hψ0 hψ8
          (by unfold Tower.TowerData.entryXOf; split_ifs <;> norm_num)⟩, hΘ₀⟩
        unfold Tower.TowerData.entryXOf; split_ifs <;> simp
      have hcap7 : ∀ u ∈ Icc (T'.pl.manStart (k + 1)) w, T'.pl.childC k u ≤ 7 :=
        fun u hu ↦ hcap u ⟨ht0D.le.trans hu.1, hu.2⟩ hu.1
      have h63 := childC_le_63_of_dressed K hK χ₀ hχ η Cn b T k βnext Λnext aPrevNext c T' t₁ hk hSR
          hrun hreg hϖ hψ0 hψ100 hΘ₀ hD.lw
        hbox' w ⟨hms, hw.2⟩ hU38 hdm hcap7 w ⟨hms, le_rfl⟩
      exact ⟨h63, by linarith [hkh.1], hkh.2⟩
    · obtain ⟨-, -, -, -, -, hz1, hz2, hk1, hk2⟩ := hwinF w ⟨hw.1, le_min le_rfl hms.le⟩
      have hzdef : T'.pl.childZ k w = T'.pl.childC k w / T'.pl.psi0 (k + 1) := rfl
      rw [hzdef] at hz1 hz2
      rw [le_div_iff₀ hψ0] at hz1
      rw [div_le_iff₀ hψ0] at hz2
      refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  obtain ⟨hC63, hK1, hK2⟩ := hCK
  have hkpos : 0 < T'.pl.khat k w := by linarith
  have hxk : T'.pl.xiN k w ≠ 0 := by
    intro h0
    have : T'.pl.khat k w = 0 := by
      change inner ℝ (perp (T'.pl.xiN (k + 1) w)) ((‖T'.pl.xiN k w‖)⁻¹ • T'.pl.xiN k w) = 0
      rw [h0, smul_zero, inner_zero_right]
    linarith
  have hunit : ‖(‖T'.pl.xiN k w‖)⁻¹ • T'.pl.xiN k w‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hxk)]
  have hpars := BoussinesqBlowup.Tower.chain_drive_man_budget_aux_parseval (T'.pl.xiN (k + 1) w)
      ((‖T'.pl.xiN k w‖)⁻¹ • T'.pl.xiN k w) hunit
  have hkdef : inner ℝ (perp (T'.pl.xiN (k + 1) w)) ((‖T'.pl.xiN k w‖)⁻¹ • T'.pl.xiN k w) =
      T'.pl.khat k w := rfl
  have hC : inner ℝ (T'.pl.xiN (k + 1) w) ((‖T'.pl.xiN k w‖)⁻¹ • T'.pl.xiN k w) =
      T'.pl.childC k w * T'.pl.khat k w / T'.pl.psi0 (k + 1) := by
    have : T'.pl.childC k w =
        T'.pl.psi0 (k + 1) * inner ℝ (T'.pl.xiN (k + 1) w) ((‖T'.pl.xiN k w‖)⁻¹ • T'.pl.xiN k w) /
        T'.pl.khat k w := rfl
    rw [this]; field_simp
  rw [hC, hkdef] at hpars
  have hCKsq : (T'.pl.childC k w * T'.pl.khat k w) ^ 2 ≤ (63 / 10 * 1.002) ^ 2 := by cega
  have hsq : (T'.pl.psi0 (k + 1) * ‖T'.pl.xiN (k + 1) w‖) ^ 2 < (65 / 10) ^ 2 := by
    have hK2' : T'.pl.khat k w ^ 2 ≤ 1.002 ^ 2 := pow_le_pow_left₀ hkpos.le hK2 2
    have hψ2 : T'.pl.psi0 (k + 1) ^ 2 ≤ (1 / 100) ^ 2 := pow_le_pow_left₀ hψ0.le hψ100 2
    have hψne : T'.pl.psi0 (k + 1) ≠ 0 := hψ0.ne'
    calc (T'.pl.psi0 (k + 1) * ‖T'.pl.xiN (k + 1) w‖) ^ 2
        = (T'.pl.childC k w * T'.pl.khat k w) ^ 2 + T'.pl.psi0 (k + 1) ^ 2 *
          T'.pl.khat k w ^ 2 := by
          grind
      _ ≤ (63 / 10 * 1.002) ^ 2 + (1 / 100) ^ 2 * 1.002 ^ 2 :=
          add_le_add hCKsq (mul_le_mul hψ2 hK2' (by positivity) (by positivity))
      _ < (65 / 10) ^ 2 := by norm_num
  have hlt65 : T'.pl.psi0 (k + 1) * ‖T'.pl.xiN (k + 1) w‖ < 65 / 10 :=
    (pow_lt_pow_iff_left₀ (mul_nonneg hψ0.le (norm_nonneg _)) (by norm_num) two_ne_zero).1 hsq
  have hξN : ‖T'.pl.xi (k + 1) w‖ = T'.pl.N (k + 1) * ‖T'.pl.xiN (k + 1) w‖ := by
    simp only [Tower.TowerData.xi, norm_smul, Real.norm_of_nonneg hNpos.le]
  rw [hξN, lt_div_iff₀ hψ0]
  calc T'.pl.N (k + 1) * ‖T'.pl.xiN (k + 1) w‖ * T'.pl.psi0 (k + 1)
      = T'.pl.N (k + 1) * (T'.pl.psi0 (k + 1) * ‖T'.pl.xiN (k + 1) w‖) := by ring
    _ < T'.pl.N (k + 1) * (65 / 10) := mul_lt_mul_of_pos_left hlt65 hNpos
    _ = 6.5 * T'.pl.N (k + 1) := by ring

/-- Strict H2 bounds for the growing child at `w`: both directions of its deformation are below
`10 / psi0 (k + 1)`, and its wave vector length lies strictly between `2^(-1/2) N (k + 1)` and
`6.5 N (k + 1) / psi0 (k + 1)`. -/
theorem growing_H2strict_ring :
    (∀ u ∈ Icc (T'.pl.tIn (k + 1)) w, ‖T'.pl.Phi (k + 1) u w‖ < 10 / T'.pl.psi0 (k + 1) ∧
      ‖T'.pl.Phi (k + 1) w u‖ < 10 / T'.pl.psi0 (k + 1)) ∧
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) * T'.pl.N (k + 1) < ‖T'.pl.xi (k + 1) w‖ ∧ ‖T'.pl.xi (k + 1) w‖ <
        6.5 * T'.pl.N (k + 1) / T'.pl.psi0 (k + 1) := by
  exact ⟨growing_H2strict_ring_s_root_1_cell_deform (hD := hD) (hrun := hrun)
      (hreg := hreg) (hlam := hlam)
      (hpa := hpa) (hLO := hLO) (hera := hera) (hAM_def := hAM_def) (hw := hw)
      (hlt := hlt) (hcar := hcar)
      (hrec := hrec) (hman := hman) (hentry := hentry) (hcap := hcap) (hwinF := hwinF)
      (hres := hres) (hold := hold) (hrecs := hrecs),
    growing_H2strict_ring_s_root_1_cell_stretchLower (hw := hw) (hman := hman) (hwinF := hwinF),
    growing_H2strict_ring_s_root_1_cell_stretchUpper (hD := hD) (hrun := hrun)
      (hreg := hreg) (hlam := hlam)
      (hpa := hpa) (hw := hw) (hcar := hcar) (hman := hman) (hentry := hentry) (hcap := hcap)
      (hwinF := hwinF)⟩

end H2StrictCell
end Chain
end Tower
end EulerBlowup.Ring
