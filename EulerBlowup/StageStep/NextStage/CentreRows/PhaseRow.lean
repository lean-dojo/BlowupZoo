/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed
import EulerBlowup.Layer.Stage.NodeLip
import EulerBlowup.TowerData.CentreWeight
import Mathlib.Algebra.Order.Field.GeomSum

public import EulerBlowup.StageStep.NextStage.CentreRows.GrowingNode
import EulerBlowup.Evolution.MemberRuns.PreCrossing.TowerRows

/-!
# The phase row of the centre

The phase row (`pdeR_rowPhase`): on the step window the base phase offset satisfies
`|basePhaseOff u| ≤ u N 1 ^ (-2 + 2 betaL 1)` times a gauge. Inside the core of the profile the
base velocity at the centre is orthogonal to `xiN 0`, so the base phase moves only with the layer
velocities at the centre. These are bounded through the structure of the layer velocity at the
centre (`pdeR_rowPhase_s_asm_6_aux_site_struct`, `pdeR_rowPhase_s_asm_6_aux_layer_site`) and, for
the parked layers, by `N j ^ (-2 + 5β)` (`pdeR_rowPhase_s_ba_1_aux_tail`).
`vLayer_small_delta_absorbed_ring` bounds the velocity of layer `n` at the centre by
`N n ^ (-2 + 5β)` when its node is close.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower
open BoussinesqBlowup.Layer
section Rows
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
  (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts)
  (b : RingBaseParams g) (T T' : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)
    (c : Tower.ControlMember Tower.flatScheme) (t₁ ts : ℝ)
  (m : ℕ)

/-- Inside the core of the profile, the base layer velocity at the centre is the explicit multiple
`(rad xc)⁻¹ (Om0 / N0²) r₀ N0 sin (N0 basePhaseOff) · rotJ (xiN 0)` of the rotated base wave
vector. -/
private theorem pdeR_rowPhase_s_ba_1_aux_base_site_eq {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (b : RingBaseParams g)
    (T' : TowerData g κc Pr) {Cg : ℝ → ℝ} (hB : T'.BaseOKRing Cg b) (u : ℝ) (hu : 0 ≤ u) (ρ : ℝ)
    (hf1 : ∀ y : R2, ‖y‖ ≤ ρ → Pr.f y = 1) (hcore : ‖T'.xc u‖ < ρ * b.ell0) :
    T'.pl.uL 0 u 0 =
      ((g.rad (T'.xc u))⁻¹ * (T'.pl.Om0 u / T'.pl.base.N0 ^ 2 * g.r₀ * T'.pl.base.N0 *
        Real.sin (T'.pl.base.N0 * T'.basePhaseOff u))) • Frame.rotJ (T'.pl.xiN 0 u) := by
  have hl := hB.layer0 u hu
  simp only at hl
  obtain ⟨-, huL, -⟩ := hl
  have hFd : Differentiable ℝ (fun y : R2 ↦ Pr.f (b.ell0⁻¹ • y)) := fun y ↦ by
    have h := ((Pr.hf.smooth.smooth.differentiable (by simp)) (b.ell0⁻¹ • y)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).const_smul b.ell0⁻¹)
    exact h.differentiableAt
  have h0 := huL (T'.xc u)
  rw [sub_self] at h0
  obtain ⟨hF1, -, hFg⟩ := row11_Lnode0_ring_s_cyl_0_aux_flat Pr.f b.ell0 ρ b.ell0_pos hf1
      (T'.xc u) hcore
  obtain ⟨heq, -⟩ :=
    row11_Lnode0_ring_aux_vOfPsi g (T'.pl.Om0 u / T'.pl.base.N0 ^ 2 * g.r₀) T'.pl.base.N0
    (T'.basePhaseOff u) (T'.pl.xiN 0 u) (T'.xc u) (fun y : R2 ↦ Pr.f (b.ell0⁻¹ • y)) hFd (T'.xc u)
  rw [h0, heq, hFg, smul_zero, add_zero, sub_self, inner_zero_right, zero_add]
  have hF1' : Pr.f (b.ell0⁻¹ • T'.xc u) = 1 := hF1
  rw [hF1', mul_one]

/-- Inside the core of the profile, the base layer velocity at the centre is orthogonal to `xiN
0`. -/
private theorem pdeR_rowPhase_s_ba_1_aux_base_site_perp {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (b : RingBaseParams g)
    (T' : TowerData g κc Pr) {Cg : ℝ → ℝ} (hB : T'.BaseOKRing Cg b) (u : ℝ) (hu : 0 ≤ u) (ρ : ℝ)
    (hf1 : ∀ y : R2, ‖y‖ ≤ ρ → Pr.f y = 1) (hcore : ‖T'.xc u‖ < ρ * b.ell0) :
    inner ℝ (T'.pl.xiN 0 u) (T'.pl.uL 0 u 0) = 0 := by
  rw [pdeR_rowPhase_s_ba_1_aux_base_site_eq b T' hB u hu ρ hf1 hcore, inner_smul_right,
    (row11_Lnode0_ring_aux_rotJ 0 (T'.pl.xiN 0 u) (T'.pl.xiN 0 u)).2.2, mul_zero]

/-- Inside the core of the profile, the base layer velocity at the centre is at most
`2 |Om0 u| |basePhaseOff u|`. -/
theorem pdeR_rowPhase_s_ba_1_aux_base_site_le {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (b : RingBaseParams g)
    (T' : TowerData g κc Pr) {Cg : ℝ → ℝ} (hB : T'.BaseOKRing Cg b) (u : ℝ) (hu : 0 ≤ u) (ρ : ℝ)
    (hf1 : ∀ y : R2, ‖y‖ ≤ ρ → Pr.f y = 1) (hcore : ‖T'.xc u‖ < ρ * b.ell0)
    (hxc : ‖T'.xc u‖ ≤ g.r₀ / 2) :
    ‖T'.pl.uL 0 u 0‖ ≤ 2 * |T'.pl.Om0 u| * |T'.basePhaseOff u| := by
  have hr0 := g.r₀_pos
  have hσ : Real.sqrt (κc * T'.pl.base.A0) = Real.sqrt 1e5 := by rw [hB.normalisation]
  have hN0pos : 0 < T'.pl.base.N0 := by
    have h := hB.N0_ge
    rw [hσ] at h
    have : 0 < Real.sqrt 1e5 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hξ : ‖T'.pl.xiN 0 u‖ = 1 := by
    have hx : T'.pl.xiN 0 u = Layer.frameE2 (T'.pl.ψ u) := by simp [Tower.TowerData.xiN]
    rw [hx]; exact BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
  have hJ : ‖Frame.rotJ (T'.pl.xiN 0 u)‖ = 1 := by
    rw [(row11_Lnode0_ring_s_cyl_0_aux_frame 0 (T'.pl.xiN 0 u) 0).2.2.1, hξ]
  have hrad : g.r₀ / 2 ≤ g.rad (T'.xc u) := by
    change g.r₀ / 2 ≤ g.r₀ + T'.xc u 1
    have h1 : |T'.xc u 1| ≤ ‖T'.xc u‖ := by
      have := PiLp.norm_apply_le (T'.xc u) 1
      rwa [Real.norm_eq_abs] at this
    have := (abs_le.mp (h1.trans hxc)).1
    linarith
  have hrad0 : 0 < g.rad (T'.xc u) := lt_of_lt_of_le (by linarith) hrad
  have hradinv : (g.rad (T'.xc u))⁻¹ ≤ 2 / g.r₀ := by
    rw [inv_eq_one_div, div_le_div_iff₀ hrad0 hr0]; linarith
  rw [pdeR_rowPhase_s_ba_1_aux_base_site_eq b T' hB u hu ρ hf1 hcore, norm_smul, hJ, mul_one,
      Real.norm_eq_abs,
    abs_mul, abs_inv, abs_of_pos hrad0, abs_mul, abs_mul, abs_mul, abs_div,
      abs_of_pos (pow_pos hN0pos 2), abs_of_pos hr0,
    abs_of_pos hN0pos]
  have hsin : |Real.sin (T'.pl.base.N0 * T'.basePhaseOff u)| ≤
      T'.pl.base.N0 * |T'.basePhaseOff u| := by
    refine Real.abs_sin_le_abs.trans ?_
    rw [abs_mul, abs_of_pos hN0pos]
  calc (g.rad (T'.xc u))⁻¹ * (|T'.pl.Om0 u| / T'.pl.base.N0 ^ 2 * g.r₀ * T'.pl.base.N0 *
          |Real.sin (T'.pl.base.N0 * T'.basePhaseOff u)|)
      ≤ (2 / g.r₀) * (|T'.pl.Om0 u| / T'.pl.base.N0 ^ 2 * g.r₀ * T'.pl.base.N0 *
          (T'.pl.base.N0 * |T'.basePhaseOff u|)) :=
        mul_le_mul hradinv (mul_le_mul_of_nonneg_left hsin (by positivity)) (by positivity)
              (by positivity)
    _ = 2 * |T'.pl.Om0 u| * |T'.basePhaseOff u| := by field_simp

/-- The shear map `shearCLM ξ` applied to `d` has norm `|⟨ξ / ‖ξ‖, d⟩|`. -/
private theorem pdeR_rowPhase_s_asm_6_aux_shear_apply (ξ d : R2) :
    ‖Layer.shearCLM ξ d‖ = |inner ℝ ((‖ξ‖)⁻¹ • ξ) d| := by
  by_cases hξ : ξ = 0
  · subst hξ; simp [Layer.shearCLM]
  have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have h1 : Layer.shearCLM ξ d = (‖ξ‖ ^ 2)⁻¹ • (inner ℝ ξ d • Layer.perp ξ) := by rfl
  rw [h1, norm_smul, norm_smul, Tower.frame2D_facts_aux_norm_perp, real_inner_smul_left,
      Real.norm_eq_abs, Real.norm_eq_abs,
    abs_mul, abs_inv, abs_inv, abs_of_pos (pow_pos hn 2), abs_of_pos hn]
  field_simp

/-- The normalized wave vector `xiHat m u` has norm at most 1. -/
private theorem pdeR_rowPhase_s_asm_6_aux_xiHat_norm_le {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles}
    (T' : TowerData g κc Pr) (m : ℕ) (u : ℝ) :
    ‖T'.xiHat m u‖ ≤ 1 := by
  unfold TowerData.xiHat TowerData.Nprime
  by_cases h : T'.pl.xi m u = 0
  · rw [h]; simp
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

/-- Telescopes the node offsets: `nodeRel j = nodeRel (j + n) - ∑_{j ≤ i < j + n} sepVec i`. -/
private theorem pdeR_rowPhase_s_asm_6_aux_telescope {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T' : TowerData g κc Pr) (j n : ℕ) (u : ℝ) :
    T'.nodeRel j u = T'.nodeRel (j + n) u - ∑ i ∈ Finset.Ico j (j + n), T'.sepVec i u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right j n), ih]
    simp only [TowerData.nodeRel, TowerData.sepVec]
    abel

/-- The normal offset of node `j` is bounded by its normal separation, the later separations and the
offset of node `k + 1`. -/
private theorem pdeR_rowPhase_s_asm_6_aux_normal_offset {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles}
    (T' : TowerData g κc Pr) (j k : ℕ)
    (hj : j ≤ k) (u : ℝ) :
    |inner ℝ (T'.xiHat j u) (T'.nodeRel j u)| ≤
      |T'.sepPerp j u| + ∑ i ∈ Finset.Ico (j + 1) (k + 1),
          ‖T'.sepVec i u‖ + ‖T'.nodeRel (k + 1) u‖ := by
  obtain ⟨n, hn⟩ : ∃ n, k + 1 = j + (n + 1) := ⟨k - j, by omega⟩
  have htel := pdeR_rowPhase_s_asm_6_aux_telescope T' j (n + 1) u
  rw [← hn] at htel
  have hsplit : ∑ i ∈ Finset.Ico j (k + 1), T'.sepVec i u =
      T'.sepVec j u + ∑ i ∈ Finset.Ico (j + 1) (k + 1), T'.sepVec i u :=
    Finset.sum_eq_sum_Ico_succ_bot (by omega) _
  have hξ := pdeR_rowPhase_s_asm_6_aux_xiHat_norm_le T' j u
  have hin : ∀ v : R2, |inner ℝ (T'.xiHat j u) v| ≤ ‖v‖ := fun v ↦
    (abs_real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg v])
  rw [htel, hsplit, inner_sub_right, inner_add_right]
  have hperp : inner ℝ (T'.xiHat j u) (T'.sepVec j u) = T'.sepPerp j u := rfl
  rw [hperp]
  have hsum : |inner ℝ (T'.xiHat j u) (∑ i ∈ Finset.Ico (j + 1) (k + 1), T'.sepVec i u)| ≤
      ∑ i ∈ Finset.Ico (j + 1) (k + 1), ‖T'.sepVec i u‖ := by
    rw [inner_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hin _)
  have h1 := hin (T'.nodeRel (k + 1) u)
  have habs : ∀ a b c : ℝ, |a - (b + c)| ≤ |a| + |b| + |c| := fun a b c ↦ by grind
  linarith [habs (inner ℝ (T'.xiHat j u) (T'.nodeRel (k + 1) u)) (T'.sepPerp j u)
    (inner ℝ (T'.xiHat j u) (∑ i ∈ Finset.Ico (j + 1) (k + 1), T'.sepVec i u)),
      abs_nonneg (T'.sepPerp j u)]

/-- Triangle inequality step: `vd - v0 + Ω Sd = rem` gives `‖vd‖ ≤ ‖v0‖ + |Ω| ‖Sd‖ + ‖rem‖`. -/
private theorem pdeR_rowPhase_s_asm_6_aux_struct_norm (vd v0 Sd rem : R2) (Ω : ℝ)
    (h : vd - v0 + Ω • Sd = rem) :
    ‖vd‖ ≤ ‖v0‖ + |Ω| * ‖Sd‖ + ‖rem‖ := by
  have : vd = v0 + (-(Ω • Sd)) + rem := by rw [← h]; abel
  rw [this]
  refine (norm_add₃_le).trans ?_
  rw [norm_neg, norm_smul, Real.norm_eq_abs]

/-- Structure of the layer velocity at the centre: `‖uL n u 0‖` is at most the node velocity, plus
`3.4 sigmaFlat n` times the normal offset of the node, plus the Taylor remainder in `‖nodeRel n u‖`
times the explicit velocity constant. -/
private theorem pdeR_rowPhase_s_asm_6_aux_site_struct {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (T' : TowerData g κc Pr) (Cr : ℝ → ℝ) (n : ℕ)
    (hn1 : 1 ≤ n) (s : ℝ)
    (hst : T'.StagePDEAtRing Cr n s) (hsz : T'.StageSizesAtRing K hK χ₀ hχ Cr n s)
    (hCg : 0 < Cr (T'.pl.P n).β)
    (hthr : NvlNthrRingOf g K hK Pr (T'.pl.P n).β (Cr (T'.pl.P n).β) χ₀ hχ ≤ T'.pl.N n)
    (u : ℝ) (hun : u ∈ Icc (T'.pl.tIn n) s) (hΩpl : |T'.pl.Omega n u| ≤ 3.3 * T'.pl.sigmaFlat n)
    (hdsmall : ‖T'.nodeRel n u‖ ≤ T'.pl.N n ^ (-2 + 9 / 4 * (T'.pl.P n).β)) :
    ‖T'.pl.uL n u 0‖ ≤ ‖T'.vNode n u‖ + 3.4 * T'.pl.sigmaFlat n * |inner ℝ (T'.xiHat n u)
      (T'.nodeRel n u)| +
      NvlCRingOf g K hK Pr (T'.pl.P n).β (Cr (T'.pl.P n).β) χ₀ hχ *
        Real.log (T'.pl.N n) ^ NvlCRingOf g K hK Pr (T'.pl.P n).β (Cr (T'.pl.P n).β) χ₀ hχ *
        (T'.pl.N n ^ (T'.pl.P n).β * T'.gaugeL Cr n) *
        (T'.pl.N n ^ (-(2 * (T'.pl.P n).β)) * ‖T'.nodeRel n u‖ +
          T'.pl.N n * ‖T'.nodeRel n u‖ ^ 2) := by
  classical
  have hn0 : n ≠ 0 := by omega
  have hNP : T'.pl.N n = (T'.pl.P n).N := by
    change (if n = 0 then T'.pl.base.N0 else (T'.pl.P n).N) = _; rw [ite_eq_right hn0]
  have hσ0 : 0 ≤ T'.pl.sigmaFlat n := Real.sqrt_nonneg _
  obtain ⟨R, hKin, hAmp, Kc', hRec, -, εr, -, hDress⟩ := hst
  obtain ⟨R', hKin', tv, -, -, hΩeq, -, -, hu', -⟩ := hsz
  have hcong := layerR_congr_of_isKinOnRing K T' n s (T'.pl.N (n - 1)) χ₀ R R' hKin hKin'
  have hspec := Classical.choose_spec (Classical.choose_spec
    (Layer.vLayer_nodeLip_struct_ring g K hK Pr (T'.pl.P n).β (max (Cr (T'.pl.P n).β) 0)
      (le_max_right (Cr (T'.pl.P n).β) 0) χ₀ hχ))
  have hRec' : Layer.RecipeHyp (T'.pl.P n) R Kc' (T'.pl.N (n - 1)) (max (Cr (T'.pl.P n).β) 0) := by
    rw [max_eq_left hCg.le]; exact hRec
  have hthr' : NvlNthrRingOf g K hK Pr (T'.pl.P n).β (Cr (T'.pl.P n).β) χ₀ hχ ≤ (T'.pl.P n).N := by
    rw [← hNP]; exact hthr
  have hgaugeR : (T'.pl.P n).gauge (max (Cr (T'.pl.P n).β) 0) = T'.gaugeL Cr n := by
    rw [max_eq_left hCg.le]; rfl
  set d : R2 := -T'.nodeRel n u with hddef
  have hdn : ‖d‖ = ‖T'.nodeRel n u‖ := norm_neg _
  have hdsmall' : ‖d‖ ≤ (T'.pl.P n).N ^ (-2 + 9 / 4 * (T'.pl.P n).β) := by
    rw [hdn, ← hNP]; exact hdsmall
  obtain ⟨-, -, -, hstruct⟩ := hspec (T'.pl.P n) rfl hthr' R Kc' (T'.pl.N (n - 1)) hRec' hAmp u hun
  have hrem := hstruct d hdsmall'
  rw [hgaugeR] at hrem
  set ΩR : ℝ := R.Omega (T'.pl.P n).N (Layer.ramp Pr (T'.nbg n s) (T'.pl.N (n - 1)))
      (T'.pl.P n).thetaSeed u
  have hsite : T'.pl.uL n u 0 = Layer.vLayer K Pr (T'.pl.P n) R (T'.pl.N (n - 1)) χ₀ u d := by cas
  have hnode : T'.vNode n u = Layer.vLayer K Pr (T'.pl.P n) R (T'.pl.N (n - 1)) χ₀ u 0 := by
    unfold TowerData.vNode; rw [hu' u hun, (hcong u hun 0).2.2.1, sub_self]
  have hΩid := hΩeq hn1 u hun
  rw [← (hcong u hun 0).2.2.2.2.2.2] at hΩid
  have himu : |(T'.nbg n s).imu u| ≤ 1e-7 := R1primeRowRing_above_s_pot_0_aux_imu R hDress hun
  have hΩR : |ΩR| ≤ 3.4 * T'.pl.sigmaFlat n := by
    have hsg : |Tower.TowerData.sgnAmp| = 1 := by unfold Tower.TowerData.sgnAmp; norm_num
    have hexp : Real.exp (-(T'.nbg n s).imu u) ≥ Real.exp (-1e-7) :=
      Real.exp_le_exp.2 (by linarith [(abs_le.1 himu).2])
    have he0 : 0 < Real.exp (-(T'.nbg n s).imu u) := Real.exp_pos _
    have h1 : |T'.pl.Omega n u| = Real.exp (-(T'.nbg n s).imu u) * |ΩR| := by
      rw [hΩid, abs_mul, abs_mul, hsg, one_mul, abs_of_pos he0]
    have h2 : Real.exp (-1e-7) * |ΩR| ≤ 3.3 * T'.pl.sigmaFlat n := by
      refine le_trans (mul_le_mul_of_nonneg_right hexp (abs_nonneg _)) ?_
      rw [← h1]; exact hΩpl
    have he7 : (0.99 : ℝ) ≤ Real.exp (-1e-7) := by cega
    have h3 : 0.99 * |ΩR| ≤ 3.3 * T'.pl.sigmaFlat n :=
      le_trans (mul_le_mul_of_nonneg_right he7 (abs_nonneg _)) h2
    linarith [abs_nonneg ΩR, hσ0]
  have hxi : R.xi (T'.pl.P n).N u = T'.pl.xi n u := by
    rw [← hNP]; exact (K0b_xi_eq T' n s R hKin u hun).symm
  have hS : ‖Layer.shearCLM (R.xi (T'.pl.P n).N u) d‖ =
      |inner ℝ (T'.xiHat n u) (T'.nodeRel n u)| := by
    rw [hxi, pdeR_rowPhase_s_asm_6_aux_shear_apply, hddef, inner_neg_right, abs_neg]
    rfl
  have hmain :=
    pdeR_rowPhase_s_asm_6_aux_struct_norm (Layer.vLayer K Pr (T'.pl.P n) R (T'.pl.N (n - 1)) χ₀ u d)
    (Layer.vLayer K Pr (T'.pl.P n) R (T'.pl.N (n - 1)) χ₀ u 0)
      (Layer.shearCLM (R.xi (T'.pl.P n).N u) d) _ ΩR rfl
  have hmid : |ΩR| * ‖Layer.shearCLM (R.xi (T'.pl.P n).N u) d‖ ≤
      3.4 * T'.pl.sigmaFlat n * ‖Layer.shearCLM (R.xi (T'.pl.P n).N u) d‖ :=
    mul_le_mul_of_nonneg_right hΩR (norm_nonneg _)
  have hrem' : ‖Layer.vLayer K Pr (T'.pl.P n) R (T'.pl.N (n - 1)) χ₀ u d -
      Layer.vLayer K Pr (T'.pl.P n) R (T'.pl.N (n - 1)) χ₀ u 0 +
        ΩR • Layer.shearCLM (R.xi (T'.pl.P n).N u) d‖ ≤
      NvlCRingOf g K hK Pr (T'.pl.P n).β (Cr (T'.pl.P n).β) χ₀ hχ *
        Real.log (T'.pl.P n).N ^ NvlCRingOf g K hK Pr (T'.pl.P n).β (Cr (T'.pl.P n).β) χ₀ hχ *
        ((T'.pl.P n).N ^ (T'.pl.P n).β * T'.gaugeL Cr n) *
        ((T'.pl.P n).N ^ (-(2 * (T'.pl.P n).β)) * ‖d‖ + (T'.pl.P n).N * ‖d‖ ^ 2) := hrem
  rw [hsite, hnode, ← hS, ← hdn, hNP]
  linarith [hmid, hrem', hmain]

/-- Arithmetic step of `pdeR_rowPhase_s_asm_6_aux_layer_site`: the three terms of the site structure
add up to at most `12000 GCr GEn N ^ (-2 + 2β)`. -/
private theorem pdeR_rowPhase_s_asm_6_aux_layer_arith (N β σ GCr GEn L d p Dn off v s Np : ℝ)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 80) (hN4 : 4 ≤ Real.log N) (hNpos : 0 < N)
    (hGCr1 : 1 ≤ GCr) (hGCrEn : GCr ≤ GEn) (hGq : GEn ≤ N ^ (β / 4))
    (hσ0 : 0 ≤ σ) (hσ : σ ≤ 1910 * N ^ (β / 2) * GCr) (hL : L ≤ N ^ (β / 2))
    (hd0 : 0 ≤ d) (hd : d ≤ N ^ (-2 + 2 * β) * GEn)
    (hNp : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * N ≤ Np) (hp0 : 0 ≤ p)
    (hperp : Np * p ≤ N ^ (-1 + 3 / 2 * β) * GEn)
    (hDn0 : 0 ≤ Dn) (hDn : Dn ≤ N ^ (-2 + 3 / 2 * β) * GEn / 100) (hoff : off ≤ p + Dn)
    (hv : v ≤ σ * N ^ (-2 + 3 / 2 * β) * GEn)
    (hss : s ≤ v + 3.4 * σ * off + L * (N ^ β * GCr) * (N ^ (-(2 * β)) * d + N * d ^ 2)) :
    s ≤ 12000 * GCr * GEn * N ^ (-2 + 2 * β) := by
  have hN1 : 1 ≤ N := by
    have h1 : Real.exp 1 ≤ N := by rw [← Real.le_log_iff_exp_le hNpos]; linarith
    exact le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) h1
  have hGCr0 : 0 ≤ GCr := by linarith
  have hGEn0 : 0 ≤ GEn := by linarith
  set a : ℝ := N ^ (-2 + 3 / 2 * β) with ha
  set b : ℝ := N ^ (β / 2) with hb
  set e : ℝ := N ^ (-2 + 2 * β) with he
  have ha0 : 0 < a := Real.rpow_pos_of_pos hNpos _
  have hb0 : 0 < b := Real.rpow_pos_of_pos hNpos _
  have he0 : 0 < e := Real.rpow_pos_of_pos hNpos _
  have hb1 : 1 ≤ b := Real.one_le_rpow hN1 (by linarith)
  have hab : a * b = e := by rw [ha, hb, he, ← Real.rpow_add hNpos]; ring_nf
  set X0 : ℝ := a * GEn with hX0
  have hX00 : 0 ≤ X0 := mul_nonneg ha0.le hGEn0
  have h07 : (0.7 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by cega
  have hNp0 : 0.7 * N ≤ Np := le_trans (mul_le_mul_of_nonneg_right h07 hNpos.le) hNp
  have haN : N ^ (-1 + 3 / 2 * β) = a * N := by
    rw [ha, ← Real.rpow_add_one hNpos.ne']; ring_nf
  have hp : p ≤ 1.43 * X0 := by
    have h1 : (0.7 * N) * p ≤ (a * N) * GEn := by
      calc (0.7 * N) * p ≤ Np * p := mul_le_mul_of_nonneg_right hNp0 hp0
        _ ≤ (a * N) * GEn := by rw [← haN]; exact hperp
    have h2 : N * (0.7 * p) ≤ N * X0 := by rw [hX0]; linarith [h1]
    have h3 : 0.7 * p ≤ X0 := le_of_mul_le_mul_left h2 hNpos
    linarith
  have hoff' : off ≤ 1.44 * X0 := by linarith
  have hrem1 : L * (N ^ β * GCr) * (N ^ (-(2 * β)) * d) ≤ GCr * X0 := by
    have h1 : N ^ (-(2 * β)) * d ≤ N ^ (-(2 * β)) * (e * GEn) :=
      mul_le_mul_of_nonneg_left hd (Real.rpow_nonneg hNpos.le _)
    have h2 : L * (N ^ β * GCr) ≤ b * (N ^ β * GCr) :=
      mul_le_mul_of_nonneg_right hL (mul_nonneg (Real.rpow_nonneg hNpos.le _) hGCr0)
    have hid : b * N ^ β * (N ^ (-(2 * β)) * e) = a := by
      rw [hb, he, ha, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; ring_nf
    calc L * (N ^ β * GCr) * (N ^ (-(2 * β)) * d)
        ≤ (b * (N ^ β * GCr)) * (N ^ (-(2 * β)) * (e * GEn)) :=
          mul_le_mul h2 h1 (mul_nonneg (Real.rpow_nonneg hNpos.le _) hd0)
            (mul_nonneg hb0.le (mul_nonneg (Real.rpow_nonneg hNpos.le _) hGCr0))
      _ = (b * N ^ β * (N ^ (-(2 * β)) * e)) * GCr * GEn := by ring
      _ = GCr * X0 := by rw [hid, hX0]; ring
  have hrem2 : L * (N ^ β * GCr) * (N * d ^ 2) ≤ 0.34 * (GCr * X0) := by
    have h1 : d ^ 2 ≤ (e * GEn) ^ 2 := pow_le_pow_left₀ hd0 hd 2
    have h2 : L * (N ^ β * GCr) ≤ b * (N ^ β * GCr) :=
      mul_le_mul_of_nonneg_right hL (mul_nonneg (Real.rpow_nonneg hNpos.le _) hGCr0)
    have hpow : b * N ^ (β + 1) * e * e * N ^ (β / 4) = a * N ^ (-1 + 17 / 4 * β) := by
      rw [hb, he, ha, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos,
          ← Real.rpow_add hNpos,
        ← Real.rpow_add hNpos]
      congr 1; ring
    have hid : b * N ^ β * N * e ^ 2 * N ^ (β / 4) = a * N ^ (-1 + 17 / 4 * β) := by
      rw [← hpow, Real.rpow_add_one hNpos.ne']; ring
    have hsmall : N ^ (-1 + 17 / 4 * β) ≤ 0.34 := by
      have h3 : N ^ (-1 + 17 / 4 * β) ≤ N ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      have hN4' : Real.exp 4 ≤ N := by rw [← Real.le_log_iff_exp_le hNpos]; exact hN4
      have h4 : N ^ (-(1 / 2 : ℝ)) ≤ (Real.exp 4) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (Real.exp_pos 4) hN4' (by norm_num)
      have h5 : (Real.exp 4) ^ (-(1 / 2 : ℝ)) = (Real.exp 2)⁻¹ := by cas
      have h6 : (Real.exp 2)⁻¹ ≤ 0.34 := by cega
      rw [h5] at h4
      linarith
    have hq0 : 0 ≤ b * N ^ β * N * e ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg hb0.le (Real.rpow_nonneg hNpos.le _)) hNpos.le)
          (sq_nonneg _)
    calc L * (N ^ β * GCr) * (N * d ^ 2)
        ≤ (b * (N ^ β * GCr)) * (N * (e * GEn) ^ 2) :=
          mul_le_mul h2 (mul_le_mul_of_nonneg_left h1 hNpos.le) (mul_nonneg hNpos.le (sq_nonneg _))
            (mul_nonneg hb0.le (mul_nonneg (Real.rpow_nonneg hNpos.le _) hGCr0))
      _ = (b * N ^ β * N * e ^ 2 * GEn) * GCr * GEn := by ring
      _ ≤ (b * N ^ β * N * e ^ 2 * N ^ (β / 4)) * GCr * GEn :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGq hq0) hGCr0) hGEn0
      _ = (a * N ^ (-1 + 17 / 4 * β)) * GCr * GEn := by rw [hid]
      _ ≤ (a * 0.34) * GCr * GEn :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall ha0.le) hGCr0) hGEn0
      _ = 0.34 * (GCr * X0) := by rw [hX0]; ring
  have hmid : 3.4 * σ * off ≤ 3.4 * σ * (1.44 * X0) :=
    mul_le_mul_of_nonneg_left hoff' (mul_nonneg (by norm_num) hσ0)
  have h1' : s ≤ (5.896 * σ + 1.34 * GCr) * X0 := by linarith
  have hGb : GCr ≤ b * GCr := le_mul_of_one_le_left hGCr0 hb1
  have hcoef : 5.896 * σ + 1.34 * GCr ≤ 11262.7 * (b * GCr) := by linarith
  have hfin : s ≤ 11262.7 * (b * GCr) * X0 := h1'.trans (mul_le_mul_of_nonneg_right hcoef hX00)
  have hconv : 11262.7 * (b * GCr) * X0 = 11262.7 * (GCr * GEn * e) := by rw [hX0, ← hab]; ring
  rw [hconv] at hfin
  have hpos : 0 ≤ GCr * GEn * e := mul_nonneg (mul_nonneg hGCr0 hGEn0) he0.le
  have hfin' : s ≤ 12000 * (GCr * GEn * e) := by linarith
  calc s ≤ 12000 * (GCr * GEn * e) := hfin'
    _ = 12000 * GCr * GEn * e := by ring

/-- The velocity of layer `n` at the centre is at most
`12000 gaugeL Cr n · gaugeL En n · N n ^ (-2 + 2β)`. -/
private theorem pdeR_rowPhase_s_asm_6_aux_layer_site {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (T' : TowerData g κc Pr)
    (Cr En : ℝ → ℝ) (n : ℕ)
    (hn1 : 1 ≤ n) (s u : ℝ)
    (hst : T'.StagePDEAtRing Cr n s) (hsz : T'.StageSizesAtRing K hK χ₀ hχ Cr n s)
    (hCg : 0 < Cr (T'.pl.P n).β)
    (hthr : NvlNthrRingOf g K hK Pr (T'.pl.P n).β (Cr (T'.pl.P n).β) χ₀ hχ ≤ T'.pl.N n)
    (hCl : NvlCRingOf g K hK Pr (T'.pl.P n).β (Cr (T'.pl.P n).β) χ₀ hχ *
        Real.log (T'.pl.N n) ^ NvlCRingOf g K hK Pr (T'.pl.P n).β (Cr (T'.pl.P n).β) χ₀ hχ ≤
          T'.pl.N n ^ ((T'.pl.P n).β / 2))
    (hun : u ∈ Icc (T'.pl.tIn n) s) (hΩpl : |T'.pl.Omega n u| ≤ 3.3 * T'.pl.sigmaFlat n)
    (hLn : T'.Lnode En n (T'.pl.tIn n) s) (htn : T'.pl.t n ≤ s) (htnu : T'.pl.tIn (n + 1) ≤ u)
    (hH2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * T'.pl.N n ≤ ‖T'.pl.xi n u‖)
    (hnext : ‖T'.nodeRel (n + 1) u‖ ≤ T'.pl.N n ^ (-2 + 3 / 2 * (T'.pl.P n).β) *
      T'.gaugeL En n / 100)
    (hgap : T'.pl.N n ^ (-2 + 2 * T'.betaL n) * T'.gaugeL En n ≤
      T'.pl.N n ^ (-2 + 9 / 4 * (T'.pl.P n).β))
    (hP1 : 1 ≤ T'.gaugeL Cr n ∧ T'.gaugeL Cr n ≤ T'.gaugeL En n)
    (hGq : T'.gaugeL En n ≤ T'.pl.N n ^ ((T'.pl.P n).β / 4))
    (hσ : T'.pl.sigmaFlat n ≤ 1910 * T'.pl.N n ^ ((T'.pl.P n).β / 2) * T'.gaugeL Cr n)
    (hβ : 0 < (T'.pl.P n).β ∧ (T'.pl.P n).β ≤ 1 / 80) (hN4 : 4 ≤ Real.log (T'.pl.N n)) :
    ‖T'.pl.uL n u 0‖ ≤ 12000 * T'.gaugeL Cr n * T'.gaugeL En n * T'.pl.N n ^
      (-2 + 2 * (T'.pl.P n).β) := by
  have hβL : T'.betaL n = (T'.pl.P n).β := rfl
  have hn0 : n ≠ 0 := by omega
  have hNpos : 0 < T'.pl.N n := by
    have : T'.pl.N n = (T'.pl.P n).N := by
      change (if n = 0 then T'.pl.base.N0 else (T'.pl.P n).N) = _; rw [ite_eq_right hn0]
    rw [this]; exact Real.exp_pos _
  have hdist : ‖T'.nodeRel n u‖ ≤ T'.pl.N n ^ (-2 + 2 * (T'.pl.P n).β) * T'.gaugeL En n := by
    rw [← hβL]; exact hLn.dist u hun
  have hdsmall : ‖T'.nodeRel n u‖ ≤ T'.pl.N n ^ (-2 + 9 / 4 * (T'.pl.P n).β) :=
    hdist.trans (by rw [← hβL]; exact hgap)
  have hss := pdeR_rowPhase_s_asm_6_aux_site_struct K hK χ₀ hχ T' Cr n hn1 s hst hsz hCg hthr u
      hun hΩpl hdsmall
  have hvel : ‖T'.vNode n u‖ ≤ T'.pl.sigmaFlat n * T'.pl.N n ^ (-2 + 3 / 2 * (T'.pl.P n).β) *
      T'.gaugeL En n := by
    rw [← hβL]; exact hLn.vel htn u hun
  have hsepn : T'.Nprime n u * |T'.sepPerp n u| ≤ T'.pl.N n ^ (-1 + 3 / 2 * (T'.pl.P n).β) *
      T'.gaugeL En n := by
    rw [← hβL]; exact hLn.sep_normal u hun htnu
  have hoff := pdeR_rowPhase_s_asm_6_aux_normal_offset T' n n le_rfl u
  rw [Finset.Ico_self, Finset.sum_empty, add_zero] at hoff
  have hNp : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * T'.pl.N n ≤ T'.Nprime n u := hH2
  exact pdeR_rowPhase_s_asm_6_aux_layer_arith (T'.pl.N n) (T'.pl.P n).β (T'.pl.sigmaFlat n)
      (T'.gaugeL Cr n) (T'.gaugeL En n)
    (NvlCRingOf g K hK Pr (T'.pl.P n).β (Cr (T'.pl.P n).β) χ₀ hχ *
      Real.log (T'.pl.N n) ^ NvlCRingOf g K hK Pr (T'.pl.P n).β (Cr (T'.pl.P n).β) χ₀ hχ)
    ‖T'.nodeRel n u‖ |T'.sepPerp n u| ‖T'.nodeRel (n + 1) u‖ |inner ℝ (T'.xiHat n u)
      (T'.nodeRel n u)| ‖T'.vNode n u‖ ‖T'.pl.uL n u 0‖
    (T'.Nprime n u) hβ.1 hβ.2 hN4 hNpos hP1.1 hP1.2 hGq (Real.sqrt_nonneg _) hσ hCl (norm_nonneg _)
      hdist hNp (abs_nonneg _)
    hsepn (norm_nonneg _) hnext hoff hvel (by simpa only [mul_assoc] using hss)

/-- Comparison of consecutive layers: a quantity at most `N2 ^ (-2 + 2β2) G2` with
`G2 ≤ N2 ^ (β2/4)` is at most `N1 ^ (-2 + 3β1/2) G1 / 100` for the previous layer. -/
private theorem pdeR_rowPhase_s_asm_6_aux_next_small (N1 N2 β1 β2 G1 G2 D : ℝ)
    (hN1 : 0 < N1) (hN2 : 0 < N2)
    (hlog : 2 * Real.log N1 ≤ Real.log N2) (hN4 : 4 ≤ Real.log N1) (hβ1 : 0 < β1) (hβ2 : 0 < β2)
    (hβ21 : β2 ≤ 1 / 80)
    (hG1 : 1 ≤ G1) (hG2 : G2 ≤ N2 ^ (β2 / 4)) (hD : D ≤ N2 ^ (-2 + 2 * β2) * G2) :
    D ≤ N1 ^ (-2 + 3 / 2 * β1) * G1 / 100 := by
  have hN11 : 1 ≤ N1 := by
    have h1 : Real.exp 1 ≤ N1 := by rw [← Real.le_log_iff_exp_le hN1]; linarith
    exact le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) h1
  have hN21 : 1 ≤ N2 := by
    have h1 : Real.exp 1 ≤ N2 := by rw [← Real.le_log_iff_exp_le hN2]; linarith
    exact le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) h1
  have h1 : D ≤ N2 ^ (-2 + 9 / 4 * β2) := by
    refine hD.trans ?_
    calc N2 ^ (-2 + 2 * β2) * G2 ≤ N2 ^ (-2 + 2 * β2) * N2 ^ (β2 / 4) := mul_le_mul_of_nonneg_left
          hG2 (Real.rpow_nonneg hN2.le _)
      _ = N2 ^ (-2 + 9 / 4 * β2) := by rw [← Real.rpow_add hN2]; ring_nf
  have h2 : N2 ^ (-2 + 9 / 4 * β2) ≤ N2 ^ (-(1.95 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hN21 (by linarith)
  have h3 : N2 ^ (-(1.95 : ℝ)) ≤ N1 ^ (-(3.9 : ℝ)) := by
    rw [Real.rpow_def_of_pos hN2, Real.rpow_def_of_pos hN1, Real.exp_le_exp]; nlinarith
  have h4 : N1 ^ (-(3.9 : ℝ)) = N1 ^ (-2 + 3 / 2 * β1) * N1 ^ (-(1.9 : ℝ) - 3 / 2 * β1) := by
    rw [← Real.rpow_add hN1]; ring_nf
  have h5 : N1 ^ (-(1.9 : ℝ) - 3 / 2 * β1) ≤ 1 / 100 := by
    have h6 : N1 ^ (-(1.9 : ℝ) - 3 / 2 * β1) ≤ N1 ^ (-(1.9 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN11 (by linarith)
    have hN4' : Real.exp 4 ≤ N1 := by rw [← Real.le_log_iff_exp_le hN1]; exact hN4
    have h7 : N1 ^ (-(1.9 : ℝ)) ≤ (Real.exp 4) ^ (-(1.9 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (Real.exp_pos 4) hN4' (by norm_num)
    have h8 : (Real.exp 4) ^ (-(1.9 : ℝ)) = (Real.exp 7.6)⁻¹ := by
      rw [← Real.exp_mul, ← Real.exp_neg]; norm_num
    have h9 : (Real.exp 7.6)⁻¹ ≤ 1 / 100 := by cega
    calc N1 ^ (-(1.9 : ℝ) - 3 / 2 * β1) ≤ N1 ^ (-(1.9 : ℝ)) := h6
      _ ≤ (Real.exp 7.6)⁻¹ := h8 ▸ h7
      _ ≤ 1 / 100 := h9
  have ha0 : 0 ≤ N1 ^ (-2 + 3 / 2 * β1) := Real.rpow_nonneg hN1.le _
  calc D ≤ N1 ^ (-(3.9 : ℝ)) := h1.trans (h2.trans h3)
    _ = N1 ^ (-2 + 3 / 2 * β1) * N1 ^ (-(1.9 : ℝ) - 3 / 2 * β1) := h4
    _ ≤ N1 ^ (-2 + 3 / 2 * β1) * (1 / 100) := mul_le_mul_of_nonneg_left h5 ha0
    _ ≤ N1 ^ (-2 + 3 / 2 * β1) * G1 / 100 := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) ha0

/-- The flat rates of the parked layers are below their gauges:
`sigmaFlat j ≤ 1910 N j ^ (β / 2) gaugeL Cr j`. -/
theorem pdeR_rowPhase_s_ba_1_aux_sigmaFlat_le {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (b : RingBaseParams g) {Cn : ℝ → ℝ}
    (Cr : ℝ → ℝ) (T T' : TowerData g κc Pr) (k : ℕ) (hB : T'.BaseOKRing Cn b) (hκ : 0 < κc)
    (hA : T.pl.AgreesUpTo T'.pl k) (hSR : T.StateRed Cn k)
    (hpark : ∀ j, 1 ≤ j → j ≤ k →
      0 ≤ T.pl.growth j (T.pl.t j) ∧ T.pl.growth j (T.pl.t j) * (T.pl.P j).thetaSeed ≤
        64 * (T.pl.P j).thetaPark)
    (hγ : ∀ j, 1 ≤ j → j ≤ k → 10 / T'.pl.psi0 j ≤ T'.gaugeL Cr j)
    (hP1 : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ T'.gaugeL Cr j) :
    ∀ j, 1 ≤ j → j ≤ k → T'.pl.sigmaFlat j ≤ 1910 * T'.pl.N j ^ ((T'.pl.P j).β / 2) *
      T'.gaugeL Cr j := by
  intro n hn hnk
  obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hA hSR.t_mono
  obtain ⟨-, -, hPn, hNn, -, -, -, hσn, hψn⟩ := hsc n hnk
  have hG1 : 1 ≤ T'.gaugeL Cr n := hP1 n hn hnk
  have hγn : 10 / T.pl.psi0 n ≤ T'.gaugeL Cr n := by rw [← hψn]; exact hγ n hn hnk
  rw [hσn, hNn, hPn]
  set G : ℝ := T'.gaugeL Cr n
  have hκle : κc ≤ 1e5 := by
    have h1 := T'.pl.base.A0_ge
    have h2 := hB.normalisation
    nlinarith
  obtain ⟨hg0, hup⟩ := hpark n hn hnk
  set p := T.pl.P n
  have hNeq : T.pl.N n = p.N := by unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
  have hψeq : T.pl.psi0 n = p.psi0 := rfl
  have hW3 := hSR.W3_stretch n hn hnk
  have hψpos : 0 < p.psi0 := by
    rw [← hψeq]
    by_contra h0
    push Not at h0
    have h1 := hW3.1
    nlinarith [norm_nonneg (T.pl.xiN n (T.pl.t n))]
  have hNpos : 0 < p.N := p.N_pos
  have hramp1 : T.pl.ramp n (T.pl.t n) = 1 := by
    unfold Tower.TowerData.ramp
    apply Pr.hw.one
    have hN : 0 < T.pl.N (n - 1) := TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl _
    have h1 := hSR.ramp_end n hn hnk
    have h2 : (T.pl.N (n - 1))⁻¹ ≤ T.pl.t n - T.pl.tIn n := by linarith
    have := mul_le_mul_of_nonneg_left h2 hN.le
    rwa [mul_inv_cancel₀ hN.ne'] at this
  have hseed : 0 < p.thetaSeed := p.thetaSeed_pos
  have hparkEq : p.thetaPark = p.N ^ (p.β - 1) := by
    unfold Layer.LayerParams.thetaPark; congr 1; ring
  have hAflat : T.pl.Aflat n ≤ 64 * p.N ^ p.β * ‖T.pl.xiN n (T.pl.t n)‖ := by
    change T.pl.Agrad n (T.pl.t n) ≤ _
    unfold Tower.TowerData.Agrad Tower.TowerData.Theta Tower.TowerData.xi Tower.TowerData.sgnAmp
    rw [ite_eq_right (by omega), hramp1, one_mul, norm_smul, Real.norm_eq_abs,
        hNeq, abs_of_pos hNpos]
    have habs : |(-1 : ℝ) * (p.thetaSeed * T.pl.growth n (T.pl.t n))| ≤ 64 * p.N ^ (p.β - 1) := by
      rw [abs_mul, abs_neg, abs_one, one_mul,
          abs_of_nonneg (mul_nonneg hseed.le hg0), ← hparkEq, mul_comm]
      exact hup
    have hx0 : 0 ≤ p.N * ‖T.pl.xiN n (T.pl.t n)‖ := by positivity
    calc |(-1 : ℝ) * (p.thetaSeed * T.pl.growth n (T.pl.t n))| * (p.N * ‖T.pl.xiN n (T.pl.t n)‖)
        ≤ 64 * p.N ^ (p.β - 1) * (p.N * ‖T.pl.xiN n (T.pl.t n)‖) :=
          mul_le_mul_of_nonneg_right habs hx0
      _ = 64 * (p.N ^ (p.β - 1) * p.N) * ‖T.pl.xiN n (T.pl.t n)‖ := by ring
      _ = 64 * p.N ^ p.β * ‖T.pl.xiN n (T.pl.t n)‖ := by
        rw [← Real.rpow_add_one hNpos.ne', sub_add_cancel]
  have hW : T.pl.psi0 n * ‖T.pl.xiN n (T.pl.t n)‖ ≤ 5.7 := hW3.2
  have hNβ0 : 0 ≤ p.N ^ p.β := (Real.rpow_pos_of_pos hNpos _).le
  have hA0 : 0 ≤ T.pl.Aflat n := (hSR.Aflat_pos n hnk).le
  have hψpos' : 0 < T.pl.psi0 n := by rw [hψeq]; exact hψpos
  have hAψ : T.pl.Aflat n * T.pl.psi0 n ≤ 364.8 * p.N ^ p.β := by
    have h1 := mul_le_mul_of_nonneg_right hAflat hψpos'.le
    nlinarith [mul_nonneg hNβ0 (norm_nonneg (T.pl.xiN n (T.pl.t n)))]
  have h10 : 10 ≤ G * T.pl.psi0 n := by
    have := hγn; rwa [div_le_iff₀ hψpos'] at this
  have hκAψ : κc * T.pl.Aflat n * T.pl.psi0 n ≤ 3.648e7 * p.N ^ p.β := by nlinarith
  have hκA10 : κc * T.pl.Aflat n * 10 ≤ 3.648e7 * p.N ^ p.β * G := by
    have hκA0 : 0 ≤ κc * T.pl.Aflat n := mul_nonneg hκ.le hA0
    calc κc * T.pl.Aflat n * 10 ≤
          κc * T.pl.Aflat n * (G * T.pl.psi0 n) := mul_le_mul_of_nonneg_left h10 hκA0
      _ = κc * T.pl.Aflat n * T.pl.psi0 n * G := by ring
      _ ≤ 3.648e7 * p.N ^ p.β * G := mul_le_mul_of_nonneg_right hκAψ (by linarith)
  have hfin : κc * T.pl.Aflat n ≤ 1910 ^ 2 * p.N ^ p.β * G ^ 2 := by
    have h2 : 3.648e6 * p.N ^ p.β * G ≤ 3.648e6 * p.N ^ p.β * G * G := by
      have : 0 ≤ 3.648e6 * p.N ^ p.β * G := by positivity
      nlinarith
    nlinarith [mul_nonneg hNβ0 (sq_nonneg G)]
  have hsq : (p.N ^ (p.β / 2)) ^ 2 = p.N ^ p.β := by cas
  have hR0 : 0 ≤ 1910 * p.N ^ (p.β / 2) * G := by positivity
  rw [hNeq]
  unfold Tower.TowerData.sigmaFlat
  calc Real.sqrt (κc * T.pl.Aflat n) ≤ Real.sqrt ((1910 * p.N ^ (p.β / 2) * G) ^ 2) :=
        Real.sqrt_le_sqrt (by rw [mul_pow, mul_pow, hsq]; exact hfin)
    _ = 1910 * p.N ^ (p.β / 2) * G := Real.sqrt_sq hR0

/-- Arithmetic step of `pdeR_rowPhase_s_ba_1_aux_tail`: the velocity bound of a parked layer is at
most `N ^ (-2 + 5β)`. -/
private theorem pdeR_rowPhase_s_ba_1_aux_tail_arith (N β s GR GE C v ip d uL : ℝ) (hN1 : 1 ≤ N)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 80)
    (hstruct : uL ≤ v + 3.4 * s * ip + C * (N ^ β * GR) * (N ^ (-(2 * β)) * d + N * d ^ 2))
    (hv : v ≤ s * N ^ (-2 + 3 / 2 * β) * GE) (hip0 : 0 ≤ ip) (hip : ip ≤ d)
    (hd : d ≤ N ^ (-2 + 2 * β) * GE)
    (hdsmall : d ≤ N ^ (-2 + 9 / 4 * β)) (hC : C ≤ N ^ (β / 2)) (hs0 : 0 ≤ s)
    (hs : s ≤ 1910 * N ^ (β / 2) * GR)
    (hGR1 : 1 ≤ GR) (hGRE : GR ≤ GE) (hGE : GE ≤ N ^ (β / 4)) (hsmall : N ^ (-β / 2) ≤ 1e-2) :
    uL ≤ N ^ (-2 + 5 * β) := by
  have hNpos : 0 < N := by linarith
  have hmono : ∀ a b : ℝ, a ≤ b → N ^ a ≤ N ^ b :=
    fun a b h ↦ Real.rpow_le_rpow_of_exponent_le hN1 h
  have hmul : ∀ a b : ℝ, N ^ a * N ^ b = N ^ (a + b) := fun a b ↦ (Real.rpow_add hNpos a b).symm
  have hp0 : ∀ a : ℝ, 0 ≤ N ^ a := fun a ↦ Real.rpow_nonneg hNpos.le a
  have hGR0 : 0 ≤ GR := by linarith
  have hGE0 : 0 ≤ GE := by linarith
  have hd0 : 0 ≤ d := hip0.trans hip
  have hGRA : GR ≤ N ^ (β / 4) := hGRE.trans hGE
  have hhalf : 100 ≤ N ^ (β / 2) := by
    have hpos : 0 < N ^ (β / 2) := Real.rpow_pos_of_pos hNpos _
    have hinv : N ^ (-β / 2) = (N ^ (β / 2))⁻¹ := by
      rw [show -β / 2 = -(β / 2) by ring, Real.rpow_neg hNpos.le]
    rw [hinv] at hsmall
    have h := (inv_le_comm₀ hpos (by norm_num : (0 : ℝ) < 1e-2)).1 hsmall
    linarith
  have hbeta : 8406 ≤ N ^ β := by
    have e : N ^ β = N ^ (β / 2) * N ^ (β / 2) := by rw [hmul]; congr 1; ring
    rw [e]; nlinarith [hhalf]
  have hbr : N ^ (-(2 * β)) * d + N * d ^ 2 ≤ 2 * d := by
    have h1 : N ^ (-(2 * β)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
    have h2 : N * d ≤ 1 := by
      calc N * d ≤ N ^ (1 : ℝ) * N ^ (-2 + 9 / 4 * β) := by cas
        _ = N ^ (1 + (-2 + 9 / 4 * β)) := hmul _ _
        _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right h1 hd0, mul_le_mul_of_nonneg_right h2 hd0]
  have hbr0 : 0 ≤ N ^ (-(2 * β)) * d + N * d ^ 2 := by positivity
  have hT3 : C * (N ^ β * GR) * (N ^ (-(2 * β)) * d + N * d ^ 2) ≤ 2 * N ^ (-2 + 4 * β) := by
    have hNG0 : 0 ≤ N ^ β * GR := mul_nonneg (hp0 _) hGR0
    calc C * (N ^ β * GR) * (N ^ (-(2 * β)) * d + N * d ^ 2)
        ≤ N ^ (β / 2) * (N ^ β * N ^ (β / 4)) * (2 * (N ^ (-2 + 2 * β) * N ^ (β / 4))) := by
          refine mul_le_mul (mul_le_mul hC (mul_le_mul_of_nonneg_left hGRA (hp0 _)) hNG0 (hp0 _)) ?_
              hbr0 (by positivity)
          exact hbr.trans
              (by linarith [hd.trans (mul_le_mul_of_nonneg_left hGE (hp0 (-2 + 2 * β)))])
      _ = 2 * (N ^ (β / 2) * N ^ β * N ^ (β / 4) * N ^ (-2 + 2 * β) * N ^ (β / 4)) := by ring
      _ = 2 * N ^ (-2 + 4 * β) := by grind
  have hT2 : 3.4 * s * ip ≤ 6494 * N ^ (-2 + 4 * β) := by
    calc 3.4 * s * ip ≤ 3.4 * (1910 * N ^ (β / 2) * GR) * (N ^ (-2 + 2 * β) * GE) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num)) (hip.trans hd) hip0
            (by positivity)
      _ ≤ 3.4 * (1910 * N ^ (β / 2) * N ^ (β / 4)) * (N ^ (-2 + 2 * β) * N ^ (β / 4)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hGRA (by positivity)) (by norm_num))
            (mul_le_mul_of_nonneg_left hGE (hp0 _)) (by positivity) (by positivity)
      _ = 6494 * (N ^ (β / 2) * N ^ (β / 4) * N ^ (-2 + 2 * β) * N ^ (β / 4)) := by ring
      _ = 6494 * N ^ (-2 + 3 * β) := by rw [hmul, hmul, hmul]; congr 2; ring
      _ ≤ 6494 * N ^ (-2 + 4 * β) :=
        mul_le_mul_of_nonneg_left (hmono _ _ (by linarith)) (by norm_num)
  have hT1 : v ≤ 1910 * N ^ (-2 + 4 * β) := by
    calc v ≤ s * N ^ (-2 + 3 / 2 * β) * GE := hv
      _ ≤ (1910 * N ^ (β / 2) * GR) * N ^ (-2 + 3 / 2 * β) * GE :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs (hp0 _)) hGE0
      _ ≤ (1910 * N ^ (β / 2) * N ^ (β / 4)) * N ^ (-2 + 3 / 2 * β) * N ^ (β / 4) :=
          mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hGRA (by positivity)) (hp0 _)) hGE hGE0
            (by positivity)
      _ = 1910 * (N ^ (β / 2) * N ^ (β / 4) * N ^ (-2 + 3 / 2 * β) * N ^ (β / 4)) := by ring
      _ = 1910 * N ^ (-2 + 5 / 2 * β) := by rw [hmul, hmul, hmul]; congr 2; ring
      _ ≤ 1910 * N ^ (-2 + 4 * β) :=
        mul_le_mul_of_nonneg_left (hmono _ _ (by linarith)) (by norm_num)
  have hsum : uL ≤ 8406 * N ^ (-2 + 4 * β) := by linarith
  calc uL ≤ 8406 * N ^ (-2 + 4 * β) := hsum
    _ ≤ N ^ β * N ^ (-2 + 4 * β) := mul_le_mul_of_nonneg_right hbeta (hp0 _)
    _ = N ^ (-2 + 5 * β) := by rw [hmul]; congr 1; ring

/-- Along the frequency ladder `log N j ≥ 2^(j-1) log N 1`, the bound `N j ^ (-2 + 5β)` is at most
`N 1 ^ (-2) (1/2)^(j-1)`. -/
private theorem pdeR_rowPhase_s_ba_1_aux_tail_tower (N1 Nj βj : ℝ) (j : ℕ) (hj : 2 ≤ j)
    (hN1 : 0 < N1) (hNj : 0 < Nj)
    (hL4 : 4 ≤ Real.log N1) (hlad : (2 : ℝ) ^ (j - 1) * Real.log N1 ≤ Real.log Nj)
    (hβ1 : βj ≤ 1 / 80) :
    Nj ^ (-2 + 5 * βj) ≤ N1 ^ (-2 : ℝ) * (1 / 2 : ℝ) ^ (j - 1) := by
  have hj1 : (1 : ℝ) ≤ (j : ℝ) - 1 := by
    have : (2 : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  have hpow : ((j : ℝ) - 1) + 1 ≤ (2 : ℝ) ^ (j - 1) := by
    have h := Nat.lt_two_pow_self (n := j - 1)
    have h' : ((j - 1 : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ (j - 1) := by exact_mod_cast h
    have hc : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hc] at h'; exact h'
  have hexpo : -2 + 5 * βj ≤ -(31 / 16 : ℝ) := by linarith
  have hNj1 : 1 ≤ Nj := by
    have : 0 ≤ Real.log Nj := le_trans (by positivity) hlad
    rwa [Real.log_nonneg_iff hNj] at this
  calc Nj ^ (-2 + 5 * βj) ≤ Nj ^ (-(31 / 16 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hNj1 hexpo
    _ = Real.exp (-(31 / 16) * Real.log Nj) := by rw [Real.rpow_def_of_pos hNj]; ring_nf
    _ ≤ Real.exp (-(31 / 16) * ((2 : ℝ) ^ (j - 1) * Real.log N1)) := by cas
    _ ≤ Real.exp (-2 * Real.log N1 + -(((j : ℝ) - 1) * Real.log 2)) := by
        apply Real.exp_le_exp.2
        have hl2 : Real.log 2 ≤ 1 := by cega
        have h1 : ((j : ℝ) - 1) * Real.log 2 ≤ (j : ℝ) - 1 := by nlinarith
        have h2 : 2 * Real.log N1 + ((j : ℝ) - 1) ≤
            (31 / 16) * ((2 : ℝ) ^ (j - 1) * Real.log N1) := by
          nlinarith
        linarith
    _ = N1 ^ (-2 : ℝ) * (1 / 2 : ℝ) ^ (j - 1) := by
        rw [Real.exp_add, Real.rpow_def_of_pos hN1, mul_comm (-2 : ℝ)]
        congr 1
        rw [show -(((j : ℝ) - 1) * Real.log 2) = ((j - 1 : ℕ) : ℝ) * Real.log (1 / 2) by
          rw [Nat.cast_sub (by omega), Real.log_div (by norm_num) (by norm_num), Real.log_one];
              push_cast; ring]
        rw [← Real.log_rpow (by norm_num), Real.rpow_natCast, Real.exp_log (by positivity)]

/-- Velocities of the parked layers at the centre: `‖uL j u 0‖ ≤ N j ^ (-2 + 5β)` for `1 ≤ j ≤ k`,
and `≤ N 1 ^ (-2) (1/2)^(j-1)` for `j ≥ 2`, on the step window. -/
theorem pdeR_rowPhase_s_ba_1_aux_tail {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (b : RingBaseParams g)
    (NStar Cr Cn En : ℝ → ℝ)
    (T T' : TowerData g κc Pr) (k : ℕ) (hB : T'.BaseOKRing Cn b) (hκ : 0 < κc)
    (hA : T.pl.AgreesUpTo T'.pl k)
    (hSR : T.StateRed Cn k) (hthr : ∀ m, 1 ≤ m → m ≤ k → NStar (T.pl.P m).β ≤ T.pl.N m)
    (hcg : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 8 / β + 4 ≤ Cr β) {ts : ℝ}
    (hcar : ∀ s ∈ Icc (T.pl.t k) ts, Tower.StageCond T.pl T'.pl k s)
    (hnodes : ∀ j, 1 ≤ j → j ≤ k → T'.Lnode En j (T'.pl.tIn j) ts ∧
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cr j ts ∧
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cr j ts)
    (hthrvlR : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
      NvlNthrRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ ≤ T'.pl.N j)
    (hvlCR : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
      NvlCRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ *
          Real.log (T'.pl.N j) ^ NvlCRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ ≤
            T'.pl.N j ^ ((T'.pl.P j).β / 2))
    (hgap : ∀ m, 1 ≤ m → m ≤ k → T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL En m ≤
      T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β))
    (hP1 : ∀ m, 1 ≤ m → m ≤ k → 1 ≤ T'.gaugeL Cr m ∧ T'.gaugeL Cr m ≤ T'.gaugeL En m)
    (hγ : ∀ j, 1 ≤ j → j ≤ k + 1 → 10 / T'.pl.psi0 j ≤ T'.gaugeL Cr j)
    (hpark : ∀ j, 1 ≤ j → j ≤ k →
      0 ≤ T.pl.growth j (T.pl.t j) ∧ T.pl.growth j (T.pl.t j) * (T.pl.P j).thetaSeed ≤
        64 * (T.pl.P j).thetaPark)
    (hNβ : ∀ j, 1 ≤ j → j ≤ k + 1 → T'.gaugeL En j ≤ T'.pl.N j ^ ((T'.pl.P j).β / 4) ∧
      T'.pl.N j ^ (-(T'.pl.P j).β / 2) ≤ 1e-2)
    (hL4 : ∀ j, 1 ≤ j → j ≤ k + 1 → 4 ≤ Real.log (T'.pl.N j)) :
    (∀ j, 1 ≤ j → j ≤ k → ∀ u ∈ Icc (T.pl.t k) ts, ‖T'.pl.uL j u 0‖ ≤
      T'.pl.N j ^ (-2 + 5 * (T'.pl.P j).β)) ∧
    (∀ j, 2 ≤ j → j ≤ k → ∀ u ∈ Icc (T.pl.t k) ts, ‖T'.pl.uL j u 0‖ ≤
      T'.pl.N 1 ^ (-2 : ℝ) * (1 / 2 : ℝ) ^ (j - 1)) := by
  obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hA hSR.t_mono
  have hmonoT : ∀ a c, a ≤ c → c ≤ k → T.pl.t a ≤ T.pl.t c := fun a c hac hck ↦
    (hSR.t_mono.le_iff_le (by simpa using hac.trans hck) (by simpa using hck)).2 hac
  have hNpos : ∀ i, 1 ≤ i → 0 < T'.pl.N i := fun i hi ↦ by
    have e : T'.pl.N i = (T'.pl.P i).N := by unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
    rw [e]; exact Real.exp_pos _
  have hσle := pdeR_rowPhase_s_ba_1_aux_sigmaFlat_le b Cr T T' k hB hκ hA hSR hpark
    (fun j hj hjk ↦ hγ j hj (by omega)) (fun j hj hjk ↦ (hP1 j hj hjk).1)
  have hcrude : ∀ j, 1 ≤ j → j ≤ k → ∀ u ∈ Icc (T.pl.t k) ts,
      ‖T'.pl.uL j u 0‖ ≤ T'.pl.N j ^ (-2 + 5 * (T'.pl.P j).β) := by
    intro j hj hjk u hu
    obtain ⟨htj, -, hPj, hNj, -, -, -, -, -⟩ := hsc j hjk
    obtain ⟨hβ0, hβ1, -⟩ := hSR.beta_dyadic j j hj le_rfl hjk
    rw [← hPj] at hβ0 hβ1
    have hthr' : NStar (T'.pl.P j).β ≤ T'.pl.N j := by rw [hPj, hNj]; exact hthr j hj hjk
    have hCg : 0 < Cr (T'.pl.P j).β := by
      have h1 := hcg _ hβ0 hβ1
      have h2 : 0 < 8 / (T'.pl.P j).β := by positivity
      linarith
    have htInj : T'.pl.tIn j ≤ u := by
      change T'.pl.t (j - 1) ≤ u
      rw [(hsc (j - 1) (by omega)).1]
      exact (hmonoT (j - 1) k (by omega) le_rfl).trans hu.1
    have htju : T'.pl.t j ≤ u := by rw [htj]; exact (hmonoT j k hjk le_rfl).trans hu.1
    have htjts : T'.pl.t j ≤ ts := htju.trans hu.2
    have hun : u ∈ Icc (T'.pl.tIn j) ts := ⟨htInj, hu.2⟩
    obtain ⟨hL, hst, hsz⟩ := hnodes j hj hjk
    have hdist := hL.dist u hun
    have hvel := hL.vel htjts u hun
    have hβL : T'.betaL j = (T'.pl.P j).β := rfl
    rw [hβL] at hdist hvel
    have hgap' := hgap j hj hjk
    rw [hβL] at hgap'
    have hdsmall : ‖T'.nodeRel j u‖ ≤ T'.pl.N j ^ (-2 + 9 / 4 * (T'.pl.P j).β) := hdist.trans hgap'
    have hΩpl : |T'.pl.Omega j u| ≤ 3.3 * T'.pl.sigmaFlat j :=
      ((hcar u hu).2.2.1 j hj hjk).1.Omega_le u ⟨htInj, le_rfl⟩ htju
    have hstruct := pdeR_rowPhase_s_asm_6_aux_site_struct K hK χ₀ hχ T' Cr j hj ts hst hsz hCg
      (hthrvlR T' j hj hthr') u hun hΩpl hdsmall
    have hξ1 : ‖T'.xiHat j u‖ ≤ 1 := by
      unfold TowerData.xiHat TowerData.Nprime
      rw [norm_smul, norm_inv, norm_norm]
      by_cases h0 : ‖T'.pl.xi j u‖ = 0
      · rw [h0]; simp
      · rw [inv_mul_cancel₀ h0]
    have hip : |inner ℝ (T'.xiHat j u) (T'.nodeRel j u)| ≤ ‖T'.nodeRel j u‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hξ1)
    have hN1 : 1 ≤ T'.pl.N j := by
      have h4 := hL4 j hj (by omega)
      have : 0 ≤ Real.log (T'.pl.N j) := by linarith
      rwa [Real.log_nonneg_iff (hNpos j hj)] at this
    exact pdeR_rowPhase_s_ba_1_aux_tail_arith (T'.pl.N j) (T'.pl.P j).β (T'.pl.sigmaFlat j)
        (T'.gaugeL Cr j)
      (T'.gaugeL En j) _ ‖T'.vNode j u‖ _ ‖T'.nodeRel j u‖ ‖T'.pl.uL j u 0‖ hN1 hβ0 hβ1 hstruct hvel
        (abs_nonneg _) hip
      hdist hdsmall (hvlCR T' j hj hthr') (Real.sqrt_nonneg _) (hσle j hj hjk) (hP1 j hj hjk).1
        (hP1 j hj hjk).2
      (hNβ j hj (by omega)).1 (hNβ j hj (by omega)).2
  refine ⟨hcrude, fun j hj2 hjk u hu ↦ (hcrude j (by omega) hjk u hu).trans ?_⟩
  have hlad : ∀ n : ℕ, n + 1 ≤ k → (2 : ℝ) ^ n * Real.log (T.pl.N 1) ≤
      Real.log (T.pl.N (n + 1)) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ m ih =>
      intro hmk
      have h := (hSR.S7_gauge (m + 1) (by omega) hmk).2.2.2
      have ih' := ih (by omega)
      calc (2 : ℝ) ^ (m + 1) * Real.log (T.pl.N 1) = 2 * (2 ^ m * Real.log (T.pl.N 1)) := by ring
        _ ≤ 2 * Real.log (T.pl.N (m + 1)) := by linarith
        _ ≤ Real.log (T.pl.N (m + 1 + 1)) := h
  obtain ⟨-, -, hPj, hNj, -, -, -, -, -⟩ := hsc j hjk
  obtain ⟨-, -, -, hN1', -, -, -, -, -⟩ := hsc 1 (by omega)
  obtain ⟨-, hβ1, -⟩ := hSR.beta_dyadic j j (by omega) le_rfl hjk
  rw [← hPj] at hβ1
  have hl := hlad (j - 1) (by omega)
  rw [Nat.sub_add_cancel (show 1 ≤ j by omega), ← hNj, ← hN1'] at hl
  exact pdeR_rowPhase_s_ba_1_aux_tail_tower (T'.pl.N 1) (T'.pl.N j) (T'.pl.P j).β j hj2
      (hNpos 1 le_rfl)
    (hNpos j (by omega)) (hL4 1 le_rfl (by omega)) hl hβ1

/-- The velocity of layer 1 at the centre is at most
`12000 gaugeL Cr 1 · gaugeL En 1 · N 1 ^ (-2 + 2β)` once that layer is born. -/
theorem pdeR_rowPhase_s_asm_6_aux_layer1_raw
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts k)
    (hk : 1 ≤ k)
    (hnodes : ∀ j, 1 ≤ j → j ≤ k → T'.Lnode En j (T'.pl.tIn j) ts ∧
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cr j ts ∧
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cr j ts)
    (hgrow : ∀ u ∈ Icc (T'.pl.tIn (k + 1)) ts,
      ‖T'.nodeRel (k + 1) u‖ ≤ T'.pl.N (k + 1) ^ (-2 + 2 * T'.betaL (k + 1)) * T'.gaugeL Cd (k + 1))
    (hthrvlR : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
      NvlNthrRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ ≤ T'.pl.N j)
    (hvlCR : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
      NvlCRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ *
          Real.log (T'.pl.N j) ^ NvlCRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ ≤
            T'.pl.N j ^ ((T'.pl.P j).β / 2))
    (hgap : ∀ m, 1 ≤ m → m ≤ k → T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL En m ≤
      T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β))
    (hP1 : ∀ m, 1 ≤ m → m ≤ k → 1 ≤ T'.gaugeL Cr m ∧ T'.gaugeL Cr m ≤ T'.gaugeL En m)
    (hNβ : ∀ j, 1 ≤ j → j ≤ k + 1 → T'.gaugeL En j ≤ T'.pl.N j ^ ((T'.pl.P j).β / 4) ∧
      T'.pl.N j ^ (-(T'.pl.P j).β / 2) ≤ 1e-2)
    (hσ1 : T'.pl.sigmaFlat 1 ≤ 1910 * T'.pl.N 1 ^ ((T'.pl.P 1).β / 2) * T'.gaugeL Cr 1) :
    ∀ u ∈ Icc (T.pl.t k) ts, T'.pl.tIn 1 ≤ u →
      ‖T'.pl.uL 1 u 0‖ ≤ 12000 * T'.gaugeL Cr 1 * T'.gaugeL En 1 * T'.pl.N 1 ^
        (-2 + 2 * (T'.pl.P 1).β) := by
  classical
  intro u hu htIn1u
  obtain ⟨hA, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := h.run
  have hκ := h.hyps.kpos
  have hSR := h.hyps.state.1
  obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hA.pl hSR.t_mono
  have ht' : ∀ i, i ≤ k → T'.pl.t i = T.pl.t i := fun i hi ↦ (hsc i hi).1
  have htmono : ∀ i j, i ≤ j → j ≤ k → T.pl.t i ≤ T.pl.t j := fun i j hij hjk ↦
    hSR.t_mono.monotoneOn (show i ∈ {x : ℕ | x ≤ k} from hij.trans hjk) (show j ∈
      {x : ℕ | x ≤ k} from hjk) hij
  obtain ⟨ht1, -, hP1eq, hN1eq, -, -, -, -, -⟩ := hsc 1 hk
  obtain ⟨hβ0, hβ1, -⟩ := hSR.beta_dyadic 1 1 le_rfl le_rfl hk
  rw [← hP1eq] at hβ0 hβ1
  have hCg : 0 < Cr (T'.pl.P 1).β := by
    have h1 := h.hyps.cg _ hβ0 hβ1
    have h2 : 0 < 8 / (T'.pl.P 1).β := by positivity
    linarith
  have hNst : NStar (T'.pl.P 1).β ≤ T'.pl.N 1 := by rw [hP1eq, hN1eq]; exact h.hyps.thr 1 le_rfl hk
  have hN2eq : ∀ n, 1 ≤ n → T'.pl.N n = (T'.pl.P n).N := fun n hn ↦ by
    change (if n = 0 then T'.pl.base.N0 else (T'.pl.P n).N) = _; rw [ite_eq_right (by omega)]
  have hNpos : ∀ n, 1 ≤ n → 0 < T'.pl.N n := fun n hn ↦ by rw [hN2eq n hn]; exact Real.exp_pos _
  have hts : ts ∈ Icc (T.pl.t k) t₁ := h.ts_mem
  have ht1k : T'.pl.t 1 ≤ T.pl.t k := by rw [ht1]; exact htmono 1 k hk le_rfl
  have ht1u : T'.pl.t 1 ≤ u := ht1k.trans hu.1
  have ht1s : T'.pl.t 1 ≤ ts := ht1k.trans hts.1
  have htIn2 : T'.pl.tIn 2 = T'.pl.t 1 := by change T'.pl.t (2 - 1) = T'.pl.t 1; norm_num
  have htIn2u : T'.pl.tIn (1 + 1) ≤ u := by rw [show (1 : ℕ) + 1 = 2 from rfl, htIn2]; exact ht1u
  have hun : u ∈ Icc (T'.pl.tIn 1) ts := ⟨htIn1u, hu.2⟩
  obtain ⟨⟨-, -, hL, -⟩, -, -, hH2all, -⟩ := (h.carried u hu).1
  have hΩpl : |T'.pl.Omega 1 u| ≤ 3.3 * T'.pl.sigmaFlat 1 :=
    ((hL 1 le_rfl hk).1).Omega_le u ⟨htIn1u, le_rfl⟩ ht1u
  have hH2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * T'.pl.N 1 ≤ ‖T'.pl.xi 1 u‖ :=
    ((hH2all 1 le_rfl hk).2 u ⟨htIn1u, le_rfl⟩).1
  obtain ⟨hLn, hst0, hsz0⟩ := hnodes 1 le_rfl hk
  have hst : T'.StagePDEAtRing Cr 1 ts := hst0
  have hsz : T'.StageSizesAtRing K hK χ₀ hχ Cr 1 ts := hsz0
  have hnext : ‖T'.nodeRel (1 + 1) u‖ ≤ T'.pl.N 1 ^ (-2 + 3 / 2 * (T'.pl.P 1).β) *
      T'.gaugeL En 1 / 100 := by
    rw [show (1 : ℕ) + 1 = 2 from rfl]
    have hu2 : u ∈ Icc (T'.pl.tIn 2) ts := ⟨by rw [htIn2]; exact ht1u, hu.2⟩
    have hGE2 : T'.gaugeL En 2 ≤ T'.pl.N 2 ^ ((T'.pl.P 2).β / 4) :=
      (hNβ 2 (by norm_num) (by omega)).1
    have hlog4 : 4 ≤ Real.log (T'.pl.N 2) := h.logN4 2 (by norm_num) (by omega)
    obtain ⟨G2, hG2, hD⟩ : ∃ G2 : ℝ, G2 ≤ T'.pl.N 2 ^ ((T'.pl.P 2).β / 4) ∧
        ‖T'.nodeRel 2 u‖ ≤ T'.pl.N 2 ^ (-2 + 2 * (T'.pl.P 2).β) * G2 := by
      rcases Nat.lt_or_ge 1 k with hk2 | hk1
      · exact ⟨T'.gaugeL En 2, hGE2, (hnodes 2 (by norm_num) (by omega)).1.dist u hu2⟩
      · have hk1' : k = 1 := le_antisymm hk1 hk
        subst hk1'
        refine ⟨T'.gaugeL Cd 2, ?_, hgrow u hu2⟩
        refine le_trans ?_ hGE2
        unfold TowerData.gaugeL Layer.LayerParams.gauge
        have hl1 : 1 ≤ Real.log (T'.pl.P 2).N := by rw [← hN2eq 2 (by norm_num)]; linarith
        exact Real.rpow_le_rpow_of_exponent_le hl1
            (h.hyps.cd _ (T'.pl.P 2).β_pos (T'.pl.P 2).β_le).2
    have hlog : 2 * Real.log (T'.pl.N 1) ≤ Real.log (T'.pl.N 2) := by
      rcases Nat.lt_or_ge 1 k with hk2 | hk1
      · obtain ⟨-, -, -, hN2, -, -, -, -, -⟩ := hsc 2 (by omega)
        rw [hN1eq, hN2]; exact (hSR.S7_gauge 1 le_rfl (by omega)).2.2.2
      · have hk1' : k = 1 := le_antisymm hk1 hk
        subst hk1'
        rw [hN1eq, hN2eq 2 (by norm_num)]; exact h.lamAdm.2.1
    exact pdeR_rowPhase_s_asm_6_aux_next_small (T'.pl.N 1) (T'.pl.N 2) (T'.pl.P 1).β (T'.pl.P 2).β
        (T'.gaugeL En 1) G2 _
      (hNpos 1 le_rfl) (hNpos 2 (by norm_num)) hlog (h.logN4 1 le_rfl (by omega)) hβ0
        (T'.pl.P 2).β_pos (T'.pl.P 2).β_le
      ((hP1 1 le_rfl hk).1.trans (hP1 1 le_rfl hk).2) hG2 hD
  have hsite := pdeR_rowPhase_s_asm_6_aux_layer_site K hK χ₀ hχ T' Cr En 1 le_rfl ts u hst hsz hCg
    (hthrvlR T' 1 le_rfl hNst) (hvlCR T' 1 le_rfl hNst) hun hΩpl hLn ht1s htIn2u hH2 hnext
      (hgap 1 le_rfl hk) (hP1 1 le_rfl hk)
    (hNβ 1 le_rfl (by omega)).1 hσ1 ⟨hβ0, hβ1⟩ (h.logN4 1 le_rfl (by omega))
  exact hsite

/-- When the base velocity is orthogonal to `xiN 0`, the rate of change of the base phase,
`|⟨xiN 0, xcDot⟩|`, is at most the sum of the speeds of the higher layers. -/
private theorem pdeR_rowPhase_s_asm_6_aux_rate_le {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T' : TowerData g κc Pr) (k : ℕ) {τ u : ℝ}
    (hkin : T'.NodeKinematics k τ) (hu : u ∈ Ioo 0 τ)
    (hperp : inner ℝ (T'.pl.xiN 0 u) (T'.pl.uL 0 u 0) = 0) :
    |inner ℝ (T'.pl.xiN 0 u) (T'.xcDot u)| ≤ ∑ m ∈ Finset.Ico 1 (k + 2),
        (if T'.pl.tIn m ≤ u then ‖T'.pl.uL m u 0‖ else 0) := by
  classical
  have hxi1 : ‖T'.pl.xiN 0 u‖ = 1 := by
    have : T'.pl.xiN 0 u = Layer.frameE2 (T'.pl.ψ u) := by simp [Tower.TowerData.xiN]
    rw [this, BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2]
  rw [Evolution.run_solvesStagePre_aux_xcDot T' k _ _ hkin hu, inner_sum, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < k + 2)]
  have h0 : inner ℝ (T'.pl.xiN 0 u) (if T'.pl.tIn 0 ≤
      u then T'.cwt 0 u • T'.pl.uL 0 u 0 else 0) = 0 := by
    split_ifs
    · rw [inner_smul_right, hperp, mul_zero]
    · exact inner_zero_right _
  rw [h0, zero_add]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  split_ifs with hm
  · rw [inner_smul_right, abs_mul]
    obtain ⟨hw0, hw1⟩ : 0 ≤ T'.cwt m u ∧ T'.cwt m u ≤ 1 := by
      exact T'.cwt_mem_Icc m u
    calc |T'.cwt m u| * |inner ℝ (T'.pl.xiN 0 u) (T'.pl.uL m u 0)| ≤
          1 * (‖T'.pl.xiN 0 u‖ * ‖T'.pl.uL m u 0‖) :=
          mul_le_mul (by rw [abs_of_nonneg hw0]; exact hw1) (abs_real_inner_le_norm _ _)
            (abs_nonneg _) zero_le_one
      _ = ‖T'.pl.uL m u 0‖ := by rw [hxi1]; ring
  · simp

/-- A bound `U` on the rate `|⟨xiN 0, xcDot⟩|` gives `|basePhaseOff v| ≤ v U`. -/
private theorem pdeR_rowPhase_s_asm_6_aux_envelope {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T' : TowerData g κc Pr) (k : ℕ) {τ a v U : ℝ}
    (hkin : T'.NodeKinematics k τ) (hψ : ContinuousOn T'.pl.ψ (Icc 0 τ)) (ha : 0 ≤ a)
    (hav : a ≤ v) (hv : v ≤ τ)
    (hca : |T'.basePhaseOff a| ≤ a * U)
    (hrate : ∀ s ∈ Ioo a v, |inner ℝ (T'.pl.xiN 0 s) (T'.xcDot s)| ≤ U) :
    |T'.basePhaseOff v| ≤ v * U := by
  set f : ℝ → ℝ := fun s ↦ inner ℝ (T'.pl.xiN 0 s) (T'.xcDot s)
  have hfc : ContinuousOn f (Icc 0 τ) := by
    have hfr : ContinuousOn (fun s ↦ T'.pl.xiN 0 s) (Icc 0 τ) := by
      have h1 : (fun s ↦ T'.pl.xiN 0 s) = fun s ↦ Layer.frameE2 (T'.pl.ψ s) := by
        funext s; simp [Tower.TowerData.xiN]
      have hcf : Continuous (fun ψ : ℝ ↦ Layer.frameE2 ψ) := by unfold Layer.frameE2; fun_prop
      rw [h1]; exact hcf.comp_continuousOn hψ
    exact hfr.inner hkin.centre_cont
  have hI : ∀ x y, x ∈ Icc 0 τ → y ∈ Icc 0 τ → IntervalIntegrable f volume x y := fun x y hx hy ↦
    (hfc.mono (Set.uIcc_subset_Icc hx hy)).intervalIntegrable
  have h0 : (0 : ℝ) ∈ Icc 0 τ := ⟨le_rfl, ha.trans (hav.trans hv)⟩
  have haI : a ∈ Icc 0 τ := ⟨ha, hav.trans hv⟩
  have hvI : v ∈ Icc 0 τ := ⟨ha.trans hav, hv⟩
  have hsplit : T'.basePhaseOff v = T'.basePhaseOff a + ∫ s in a..v, f s := by
    unfold TowerData.basePhaseOff
    rw [← intervalIntegral.integral_add_adjacent_intervals (hI 0 a h0 haI) (hI a v haI hvI)]
  have hint : |∫ s in a..v, f s| ≤ U * |v - a| := by
    have hae : ∀ᵐ s ∂volume, s ∈ Set.uIoc a v → ‖f s‖ ≤ U := by
      filter_upwards [MeasureTheory.Measure.ae_ne volume v] with s hsv hs
      rw [Set.uIoc_of_le hav] at hs
      rw [Real.norm_eq_abs]
      exact hrate s ⟨hs.1, lt_of_le_of_ne hs.2 hsv⟩
    have := intervalIntegral.norm_integral_le_of_norm_le_const_ae hae
    rwa [Real.norm_eq_abs] at this
  rw [abs_of_nonneg (by linarith : 0 ≤ v - a)] at hint
  rw [hsplit]
  calc |T'.basePhaseOff a + ∫ s in a..v, f s| ≤ |T'.basePhaseOff a| + |∫ s in a..v,
        f s| := abs_add_le _ _
    _ ≤ a * U + U * (v - a) := add_le_add hca hint
    _ = v * U := by ring

/-- Sums the layer speeds against `U`: a quarter for layer 1, a geometric quarter for the parked
layers and a quarter for the child. -/
private theorem pdeR_rowPhase_s_asm_6_aux_rate_sum {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T' : TowerData g κc Pr) (k : ℕ) (hk : 1 ≤ k)
    (u U : ℝ) (hU : 0 ≤ U) (bnd : ℕ → ℝ) (hbnd0 : ∀ m, 1 ≤ m → m ≤ k + 1 → 0 ≤ bnd m)
    (hbnd : ∀ m, 1 ≤ m → m ≤ k + 1 → T'.pl.tIn m ≤ u → ‖T'.pl.uL m u 0‖ ≤ bnd m)
    (h1 : bnd 1 ≤ U / 4) (htail : ∀ m, 2 ≤ m → m ≤ k → bnd m ≤ U / 4 * (1 / 2) ^ (m - 1))
    (hchild : bnd (k + 1) ≤ U / 4) :
    ∑ m ∈ Finset.Ico 1 (k + 2), (if T'.pl.tIn m ≤ u then ‖T'.pl.uL m u 0‖ else 0) ≤ U := by
  classical
  have hle : ∑ m ∈ Finset.Ico 1 (k + 2), (if T'.pl.tIn m ≤ u then ‖T'.pl.uL m u 0‖ else 0) ≤
      ∑ m ∈ Finset.Ico 1 (k + 2), bnd m := by
    refine Finset.sum_le_sum fun m hm ↦ ?_
    rw [Finset.mem_Ico] at hm
    split_ifs with h
    · exact hbnd m hm.1 (by omega) h
    · exact hbnd0 m hm.1 (by omega)
  refine hle.trans ?_
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k + 2), show k + 2 = (k + 1) + 1 from rfl,
      Finset.sum_Ico_succ_top (by omega : 1 + 1 ≤ k + 1)]
  have hgeom : ∑ m ∈ Finset.Ico (1 + 1) (k + 1), bnd m ≤ U / 4 := by
    have h2 : ∑ m ∈ Finset.Ico (1 + 1) (k + 1), bnd m ≤ ∑ m ∈ Finset.Ico (1 + 1) (k + 1),
        U / 4 * (1 / 2) ^ (m - 1) :=
      Finset.sum_le_sum fun m hm ↦ by rw [Finset.mem_Ico] at hm; exact htail m hm.1 (by omega)
    refine h2.trans ?_
    rw [← Finset.mul_sum]
    have hs : ∑ m ∈ Finset.Ico (1 + 1) (k + 1), (1 / 2 : ℝ) ^ (m - 1) ≤ 1 := by
      have : ∑ m ∈ Finset.Ico (1 + 1) (k + 1), (1 / 2 : ℝ) ^ (m - 1) = ∑ i ∈ Finset.range (k - 1),
          (1 / 2 : ℝ) ^ (i + 1) := by
        rw [Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr (by rw [show k + 1 - (1 + 1) = k - 1 from by omega]) fun i _ ↦ ?_
        congr 1; omega
      rw [this]
      calc ∑ i ∈ Finset.range (k - 1), (1 / 2 : ℝ) ^ (i + 1) = (1 / 2) * ∑ i ∈ Finset.range (k - 1),
            (1 / 2 : ℝ) ^ i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ ≤ (1 / 2) * 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            have := geom_sum_Ico_le_of_lt_one (show (0 : ℝ) ≤ 1/2 by norm_num)
                (show (1/2 : ℝ) < 1 by norm_num) (m := 0) (n := k - 1)
            simp only [pow_zero] at this
            rw [Finset.range_eq_Ico]; linarith [this, show (1 : ℝ) / (1 - 1/2) = 2 by norm_num]
        _ = 1 := by norm_num
    calc U / 4 * ∑ m ∈ Finset.Ico (1 + 1) (k + 1), (1 / 2 : ℝ) ^ (m - 1) ≤
          U / 4 * 1 := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = U / 4 := mul_one _
  linarith

/-- The phase row: on the step window the base phase offset satisfies
`|basePhaseOff u| ≤ u N 1 ^ (-2 + 2 betaL 1) gaugeL (phaseLetter En) 1`. -/
theorem pdeR_rowPhase
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts k)
    (hk : 1 ≤ k)
    (hnodes : ∀ j, 1 ≤ j → j ≤ k → T'.Lnode En j (T'.pl.tIn j) ts ∧
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cr j ts ∧
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cr j ts)
    (hgrow : ∀ u ∈ Icc (T'.pl.tIn (k + 1)) ts,
      ‖T'.nodeRel (k + 1) u‖ ≤ T'.pl.N (k + 1) ^ (-2 + 2 * T'.betaL (k + 1)) * T'.gaugeL Cd (k + 1))
    (Vc : ℝ) (hchildVel : ∀ u ∈ Icc (T.pl.t k) ts, T'.pl.tIn (k + 1) ≤ u →
      ‖T'.pl.uL (k + 1) u 0‖ ≤ Vc)
    (hVcφ : Vc ≤ T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1))
    (hphase0 : ∀ u ∈ Icc 0 (T.pl.t k),
      |T'.basePhaseOff u| ≤ u * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (phaseLetter En) 1))
    (ρ : ℝ) (hf1 : ∀ y : R2, ‖y‖ ≤ ρ → Pr.f y = 1)
    (hcore : ∀ u ∈ Icc 0 ts, ‖T'.xc u‖ < ρ * b.ell0 ∧ ‖T'.xc u‖ ≤ g.r₀ / 2)
    (hthrvlR : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
      NvlNthrRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ ≤ T'.pl.N j)
    (hvlCR : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
      NvlCRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ *
          Real.log (T'.pl.N j) ^ NvlCRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ ≤
            T'.pl.N j ^ ((T'.pl.P j).β / 2))
    (hgap : ∀ m, 1 ≤ m → m ≤ k → T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL En m ≤
          T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β))
    (hP1 : ∀ m, 1 ≤ m → m ≤ k → 1 ≤ T'.gaugeL Cr m ∧ T'.gaugeL Cr m ≤ T'.gaugeL En m)
    (hγ : ∀ j, 1 ≤ j → j ≤ k + 1 → 10 / T'.pl.psi0 j ≤ T'.gaugeL Cr j)
    (hroomφ : 48000 * (T'.gaugeL Cr 1 * T'.gaugeL En 1) ≤ T'.gaugeL (phaseLetter En) 1)
    (hpark : ∀ j, 1 ≤ j → j ≤ k → 0 ≤ T.pl.growth j (T.pl.t j) ∧
          T.pl.growth j (T.pl.t j) * (T.pl.P j).thetaSeed ≤ 64 * (T.pl.P j).thetaPark)
    (hNβ : ∀ j, 1 ≤ j → j ≤ k + 1 → T'.gaugeL En j ≤ T'.pl.N j ^ ((T'.pl.P j).β / 4) ∧
          T'.pl.N j ^ (-(T'.pl.P j).β / 2) ≤ 1e-2) :
    ∀ u ∈ Icc (T'.pl.t k) ts,
      |T'.basePhaseOff u| ≤ u *
          (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (phaseLetter En) 1) := by
  classical
  intro u hu
  obtain ⟨hA, -, -, -, -, -, -, -, -, -, -, -, hψC, -, -, -, -, -, hNK, -⟩ := h.run
  have hκ := h.hyps.kpos
  have hSR := h.hyps.state.1
  have hcar : ∀ s ∈ Icc (T.pl.t k) ts, Tower.StageCond T.pl T'.pl k s :=
    fun s hs ↦ (h.carried s hs).1.1
  obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hA.pl hSR.t_mono
  have htk : T'.pl.t k = T.pl.t k := (hsc k le_rfl).1
  have hts : ts ∈ Icc (T.pl.t k) t₁ := h.ts_mem
  have htmono : ∀ i j, i ≤ j → j ≤ k → T.pl.t i ≤ T.pl.t j := fun i j hij hjk ↦
    hSR.t_mono.monotoneOn (show i ∈ {x : ℕ | x ≤ k} from hij.trans hjk) (show j ∈
      {x : ℕ | x ≤ k} from hjk) hij
  have ht0 : 0 ≤ T.pl.t k := by have h0 := htmono 0 k (Nat.zero_le _) le_rfl; rwa [hSR.t_zero] at h0
  have hu' : u ∈ Icc (T.pl.t k) ts := by rw [htk] at hu; exact hu
  obtain ⟨_, -, hP1eq, _, -, -, -, -, -⟩ := hsc 1 hk
  obtain ⟨hβ0, hβ1, -⟩ := hSR.beta_dyadic 1 1 le_rfl le_rfl hk
  rw [← hP1eq] at hβ0 hβ1
  have hβL : T'.betaL 1 = (T'.pl.P 1).β := rfl
  have hNpos : 0 < T'.pl.N 1 := by
    have : T'.pl.N 1 = (T'.pl.P 1).N := by
      change (if (1 : ℕ) = 0 then T'.pl.base.N0 else (T'.pl.P 1).N) = _
      rw [ite_eq_right (by omega)]
    rw [this]; exact Real.exp_pos _
  have hlog4 : 4 ≤ Real.log (T'.pl.N 1) := h.logN4 1 le_rfl (by omega)
  have hN1 : 1 ≤ T'.pl.N 1 := by
    have : 0 ≤ Real.log (T'.pl.N 1) := by linarith
    rwa [Real.log_nonneg_iff hNpos] at this
  have hEnpos : 0 ≤ En (T'.pl.P 1).β := by
    have h1 := h.hyps.cg _ hβ0 hβ1
    have h2 := h.hyps.cd _ hβ0 hβ1
    have h3 : 0 < 8 / (T'.pl.P 1).β := by positivity
    linarith [h2.1, h2.2]
  have hGφ4 : 4 ≤ T'.gaugeL (phaseLetter En) 1 := by
    unfold TowerData.gaugeL Layer.LayerParams.gauge phaseLetter
    have hl : 4 ≤ Real.log (T'.pl.P 1).N := by
      have : T'.pl.N 1 = (T'.pl.P 1).N := by
        change (if (1 : ℕ) = 0 then T'.pl.base.N0 else (T'.pl.P 1).N) = _
        rw [ite_eq_right (by omega)]
      rw [← this]; exact hlog4
    have hl1 : 1 ≤ Real.log (T'.pl.P 1).N := by linarith
    calc (4 : ℝ) = 4 ^ (1 : ℝ) := (Real.rpow_one 4).symm
      _ ≤ Real.log (T'.pl.P 1).N ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) hl (by norm_num)
      _ ≤ Real.log (T'.pl.P 1).N ^ (2 * En (T'.pl.P 1).β + 8) :=
        Real.rpow_le_rpow_of_exponent_le hl1 (by linarith)
  set U : ℝ := T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (phaseLetter En) 1 with hUdef
  have he0 : 0 ≤ T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) := Real.rpow_nonneg hNpos.le _
  have hU0 : 0 ≤ U := mul_nonneg he0 (by linarith)
  have hshare1 : 12000 * T'.gaugeL Cr 1 * T'.gaugeL En 1 * T'.pl.N 1 ^ (-2 + 2 * (T'.pl.P 1).β) ≤
      U / 4 := by
    rw [hUdef, hβL]
    have : 12000 * (T'.gaugeL Cr 1 * T'.gaugeL En 1) ≤ T'.gaugeL (phaseLetter En) 1 / 4 := by
      linarith [hroomφ]
    calc 12000 * T'.gaugeL Cr 1 * T'.gaugeL En 1 * T'.pl.N 1 ^ (-2 + 2 * (T'.pl.P 1).β)
        = (12000 * (T'.gaugeL Cr 1 * T'.gaugeL En 1)) * T'.pl.N 1 ^
          (-2 + 2 * (T'.pl.P 1).β) := by ring
      _ ≤ (T'.gaugeL (phaseLetter En) 1 / 4) * T'.pl.N 1 ^ (-2 + 2 * (T'.pl.P 1).β) :=
        mul_le_mul_of_nonneg_right this he0
      _ = T'.pl.N 1 ^ (-2 + 2 * (T'.pl.P 1).β) * T'.gaugeL (phaseLetter En) 1 / 4 := by ring
  have hNe : T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) ≤ U / 4 := by
    have h2 : T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * 4 ≤
        T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (phaseLetter En) 1 :=
      mul_le_mul_of_nonneg_left hGφ4 he0
    rw [hUdef]; linarith
  have hNe2 : T'.pl.N 1 ^ (-2 : ℝ) ≤ U / 4 :=
    (Real.rpow_le_rpow_of_exponent_le hN1 (by rw [hβL]; linarith)).trans hNe
  have hchild : Vc ≤ U / 4 := hVcφ.trans hNe
  have hGCr0 : 0 ≤ T'.gaugeL Cr 1 := by linarith [(hP1 1 le_rfl hk).1]
  have hGEn0 : 0 ≤ T'.gaugeL En 1 := by linarith [(hP1 1 le_rfl hk).1, (hP1 1 le_rfl hk).2]
  have hσ := pdeR_rowPhase_s_ba_1_aux_sigmaFlat_le b Cr T T' k h.baseRun hκ hA.pl hSR hpark
    (fun j hj hjk ↦ hγ j hj (by omega)) (fun j hj hjk ↦ (hP1 j hj hjk).1)
  have hL1 := pdeR_rowPhase_s_asm_6_aux_layer1_raw K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd
      Nrow Kc b T T' k βnext Λnext
    aPrevNext c t₁ ts h hk hnodes hgrow hthrvlR hvlCR hgap hP1 hNβ (hσ 1 le_rfl hk)
  obtain ⟨-, htail⟩ := pdeR_rowPhase_s_ba_1_aux_tail K hK χ₀ hχ η b NStar Cr Cn En T T' k
      h.baseRun hκ hA.pl hSR
    h.hyps.thr h.hyps.cg hcar hnodes hthrvlR hvlCR hgap hP1 hγ hpark hNβ h.logN4
  have hrate : ∀ s ∈ Ioo (T.pl.t k) u, |inner ℝ (T'.pl.xiN 0 s) (T'.xcDot s)| ≤ U := by
    intro s hs
    have hs' : s ∈ Icc (T.pl.t k) ts := ⟨hs.1.le, hs.2.le.trans hu'.2⟩
    have hs0 : 0 < s := lt_of_le_of_lt ht0 hs.1
    have hsI : s ∈ Ioo 0 t₁ := ⟨hs0, lt_of_lt_of_le hs.2 (hu'.2.trans hts.2)⟩
    obtain ⟨hcr, -⟩ := hcore s ⟨hs0.le, hs'.2⟩
    have hperp := pdeR_rowPhase_s_ba_1_aux_base_site_perp b T' h.baseRun s hs0.le ρ hf1 hcr
    refine (pdeR_rowPhase_s_asm_6_aux_rate_le T' k hNK hsI hperp).trans ?_
    refine pdeR_rowPhase_s_asm_6_aux_rate_sum T' k hk s U hU0
      (fun m ↦
        if m = 1 then 12000 * T'.gaugeL Cr 1 * T'.gaugeL En 1 * T'.pl.N 1 ^ (-2 + 2 * (T'.pl.P 1).β)
        else if m ≤ k then T'.pl.N 1 ^ (-2 : ℝ) * (1 / 2 : ℝ) ^ (m - 1) else Vc) ?_ ?_ ?_ ?_ ?_
    · intro m _ hmk
      split_ifs with h1 h2
      · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hGCr0) hGEn0) he0
      · exact mul_nonneg (Real.rpow_nonneg hNpos.le _) (pow_nonneg (by norm_num) _)
      · have htInk : T'.pl.tIn (k + 1) ≤ s := by
          change T'.pl.t (k + 1 - 1) ≤ s; rw [Nat.add_sub_cancel, htk]; exact hs'.1
        have hm' : m = k + 1 := by omega
        exact (norm_nonneg _).trans (hm' ▸ hchildVel s hs' htInk)
    · intro m hm1 hmk hin
      split_ifs with h1 h2
      · subst h1; exact hL1 s hs' hin
      · exact htail m (by omega) h2 s hs'
      · have hm' : m = k + 1 := by omega
        subst hm'; exact hchildVel s hs' hin
    · rw [ite_eq_left rfl]; exact hshare1
    · intro m hm2 hmk
      rw [ite_eq_right (by omega), ite_eq_left hmk]
      exact mul_le_mul_of_nonneg_right hNe2 (pow_nonneg (by norm_num) _)
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact hchild
  have hca : |T'.basePhaseOff (T.pl.t k)| ≤ T.pl.t k * U := hphase0 (T.pl.t k) ⟨ht0, le_rfl⟩
  exact pdeR_rowPhase_s_asm_6_aux_envelope T' k hNK (hψC.continuousOn) ht0 hu'.1
      (hu'.2.trans hts.2) hca hrate

/-- Closed-form velocity bound of layer `n` at the centre when the node is close
(`‖nodeRel n u‖ ≤ N n ^ (-2 + 9β/4)`): the velocity constant times `N n ^ β gaugeL Cr n` times a
polynomial in `‖nodeRel n u‖`. -/
private theorem vLayer_small_delta_closed_ring (T' : TowerData g κc Pr) (Cr : ℝ → ℝ) (n : ℕ)
    (hn1 : 1 ≤ n) (s u : ℝ)
    (hst : T'.StagePDEAtRing Cr n s) (hreal : T'.RealisedAtRing K χ₀ n s)
    (hCg : 0 < Cr (T'.pl.P n).β)
    (hthr : NvlNthrRingOf g K hK Pr (T'.pl.P n).β (Cr (T'.pl.P n).β) χ₀ hχ ≤ T'.pl.N n)
    (hun : u ∈ Icc (T'.pl.tIn n) s)
    (hdsmall : ‖T'.nodeRel n u‖ ≤ T'.pl.N n ^ (-2 + 9 / 4 * (T'.pl.P n).β)) :
    ‖T'.pl.uL n u 0‖ ≤
      NvlCRingOf g K hK Pr (T'.pl.P n).β (Cr (T'.pl.P n).β) χ₀ hχ *
        Real.log (T'.pl.N n) ^ NvlCRingOf g K hK Pr (T'.pl.P n).β (Cr (T'.pl.P n).β) χ₀ hχ *
        (T'.pl.N n ^ (T'.pl.P n).β * T'.gaugeL Cr n) *
        (T'.pl.N n ^ (-2 + (T'.pl.P n).β) + ‖T'.nodeRel n u‖ +
          (T'.pl.N n ^ (-(2 * (T'.pl.P n).β)) * ‖T'.nodeRel n u‖ +
            T'.pl.N n * ‖T'.nodeRel n u‖ ^ 2)) := by
  classical
  have hn0 : n ≠ 0 := by omega
  have hNP : T'.pl.N n = (T'.pl.P n).N := by
    change (if n = 0 then T'.pl.base.N0 else (T'.pl.P n).N) = _; rw [ite_eq_right hn0]
  obtain ⟨R, hKin, hAmp, Kc', hRec, -, εr, -, _⟩ := hst
  obtain ⟨R', hKin', -, -, hu', -, -, -⟩ := hreal
  have hcong := layerR_congr_of_isKinOnRing K T' n s (T'.pl.N (n - 1)) χ₀ R R' hKin hKin'
  have hspec := Classical.choose_spec (Classical.choose_spec
    (Layer.vLayer_nodeLip_struct_ring g K hK Pr (T'.pl.P n).β (max (Cr (T'.pl.P n).β) 0)
      (le_max_right (Cr (T'.pl.P n).β) 0) χ₀ hχ))
  have hRec' : Layer.RecipeHyp (T'.pl.P n) R Kc' (T'.pl.N (n - 1)) (max (Cr (T'.pl.P n).β) 0) := by
    rw [max_eq_left hCg.le]; exact hRec
  have hthr' : NvlNthrRingOf g K hK Pr (T'.pl.P n).β (Cr (T'.pl.P n).β) χ₀ hχ ≤ (T'.pl.P n).N := by
    rw [← hNP]; exact hthr
  have hgaugeR : (T'.pl.P n).gauge (max (Cr (T'.pl.P n).β) 0) = T'.gaugeL Cr n := by
    rw [max_eq_left hCg.le]; rfl
  set d : R2 := -T'.nodeRel n u with hddef
  have hdn : ‖d‖ = ‖T'.nodeRel n u‖ := norm_neg _
  have hdsmall' : ‖d‖ ≤ (T'.pl.P n).N ^ (-2 + 9 / 4 * (T'.pl.P n).β) := by
    rw [hdn, ← hNP]; exact hdsmall
  obtain ⟨hΩR1, hv0, -, hstruct⟩ :=
    hspec (T'.pl.P n) rfl hthr' R Kc' (T'.pl.N (n - 1)) hRec' hAmp u hun
  have hrem := hstruct d hdsmall'
  rw [hgaugeR] at hrem hΩR1 hv0
  set ΩR : ℝ := R.Omega (T'.pl.P n).N (Layer.ramp Pr (T'.nbg n s) (T'.pl.N (n - 1)))
      (T'.pl.P n).thetaSeed u
  set CL : ℝ := NvlCRingOf g K hK Pr (T'.pl.P n).β (Cr (T'.pl.P n).β) χ₀ hχ *
    Real.log (T'.pl.P n).N ^ NvlCRingOf g K hK Pr (T'.pl.P n).β (Cr (T'.pl.P n).β) χ₀ hχ *
      ((T'.pl.P n).N ^ (T'.pl.P n).β * T'.gaugeL Cr n) with hCLdef
  have hsite : T'.pl.uL n u 0 = Layer.vLayer K Pr (T'.pl.P n) R (T'.pl.N (n - 1)) χ₀ u d := by cas
  have hxi : R.xi (T'.pl.P n).N u = T'.pl.xi n u := by
    rw [← hNP]; exact (K0b_xi_eq T' n s R hKin u hun).symm
  have hS : ‖Layer.shearCLM (R.xi (T'.pl.P n).N u) d‖ ≤ ‖d‖ := by
    rw [hxi, pdeR_rowPhase_s_asm_6_aux_shear_apply]
    calc |inner ℝ (T'.xiHat n u) d| ≤ ‖T'.xiHat n u‖ * ‖d‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * ‖d‖ := mul_le_mul_of_nonneg_right (pdeR_rowPhase_s_asm_6_aux_xiHat_norm_le T' n u)
          (norm_nonneg _)
      _ = ‖d‖ := one_mul _
  have hmain :=
    pdeR_rowPhase_s_asm_6_aux_struct_norm (Layer.vLayer K Pr (T'.pl.P n) R (T'.pl.N (n - 1)) χ₀ u d)
    (Layer.vLayer K Pr (T'.pl.P n) R (T'.pl.N (n - 1)) χ₀ u 0)
      (Layer.shearCLM (R.xi (T'.pl.P n).N u) d) _ ΩR rfl
  have hCL0 : 0 ≤ CL := le_trans (abs_nonneg _) (hΩR1)
  have hmid : |ΩR| * ‖Layer.shearCLM (R.xi (T'.pl.P n).N u) d‖ ≤ CL * ‖d‖ :=
    mul_le_mul hΩR1 hS (norm_nonneg _) hCL0
  have hv0' : ‖Layer.vLayer K Pr (T'.pl.P n) R (T'.pl.N (n - 1)) χ₀ u 0‖ ≤
      CL * (T'.pl.P n).N ^ (-2 + (T'.pl.P n).β) := hv0
  have hrem' : ‖Layer.vLayer K Pr (T'.pl.P n) R (T'.pl.N (n - 1)) χ₀ u d -
      Layer.vLayer K Pr (T'.pl.P n) R (T'.pl.N (n - 1)) χ₀ u 0 +
        ΩR • Layer.shearCLM (R.xi (T'.pl.P n).N u) d‖ ≤
          CL * ((T'.pl.P n).N ^ (-(2 * (T'.pl.P n).β)) * ‖d‖ + (T'.pl.P n).N * ‖d‖ ^ 2) := hrem
  rw [hsite, ← hdn, hNP]
  have : ‖Layer.vLayer K Pr (T'.pl.P n) R (T'.pl.N (n - 1)) χ₀ u d‖ ≤
      CL * ((T'.pl.P n).N ^ (-2 + (T'.pl.P n).β) + ‖d‖ +
        ((T'.pl.P n).N ^ (-(2 * (T'.pl.P n).β)) * ‖d‖ + (T'.pl.P n).N * ‖d‖ ^ 2)) := by
    linarith [hmain]
  simpa only [hCLdef, mul_assoc] using this

/-- Absorption step of `vLayer_small_delta_absorbed_ring`: the closed-form bound is at most
`N ^ (-2 + 5β)`. -/
private theorem vLayer_small_delta_ring_s_asm_6_aux_absorb (N β C G d uL : ℝ)
    (hN1 : 1 ≤ N) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1 / 80)
    (hC : C ≤ N ^ (β / 2)) (hG1 : 1 ≤ G) (hG : G ≤ N ^ (β / 4)) (hNq : N ^ (-β / 2) ≤ 1e-2)
    (hd0 : 0 ≤ d) (hd : d ≤ N ^ (-2 + 9 / 4 * β))
    (huL : uL ≤ C * (N ^ β * G) * (N ^ (-2 + β) + d + (N ^ (-(2 * β)) * d + N * d ^ 2))) :
    uL ≤ N ^ (-2 + 5 * β) := by
  have hNpos : 0 < N := by linarith
  have hX0 : 0 ≤ N ^ β * G := mul_nonneg (Real.rpow_nonneg hNpos.le _) (by linarith)
  set B0 : ℝ := N ^ (-2 + β) + d + (N ^ (-(2 * β)) * d + N * d ^ 2) with hB0
  have hB00 : 0 ≤ B0 := by rw [hB0]; positivity
  have hmono : ∀ a b : ℝ, a ≤ b → N ^ a ≤ N ^ b :=
    fun a b hab ↦ Real.rpow_le_rpow_of_exponent_le hN1 hab
  have h1 : N ^ (-2 + β) ≤ N ^ (-2 + 9 / 4 * β) := hmono _ _ (by linarith)
  have h2 : N ^ (-(2 * β)) * d ≤ N ^ (-2 + 9 / 4 * β) := by
    calc N ^ (-(2 * β)) * d ≤ N ^ (-(2 * β)) * N ^ (-2 + 9 / 4 * β) := mul_le_mul_of_nonneg_left hd
          (Real.rpow_nonneg hNpos.le _)
      _ = N ^ (-2 + β / 4) := by rw [← Real.rpow_add hNpos]; ring_nf
      _ ≤ N ^ (-2 + 9 / 4 * β) := hmono _ _ (by linarith)
  have h3 : N * d ^ 2 ≤ N ^ (-2 + 9 / 4 * β) := by
    have hd2 : d ^ 2 ≤ (N ^ (-2 + 9 / 4 * β)) ^ 2 := pow_le_pow_left₀ hd0 hd 2
    calc N * d ^ 2 ≤ N * (N ^ (-2 + 9 / 4 * β)) ^ 2 := mul_le_mul_of_nonneg_left hd2 hNpos.le
      _ = N ^ (-3 + 9 / 2 * β) := by
          rw [sq, ← Real.rpow_add hNpos, ← Real.rpow_one_add' hNpos.le (by linarith)]; ring_nf
      _ ≤ N ^ (-2 + 9 / 4 * β) := hmono _ _ (by linarith)
  have hB : B0 ≤ 4 * N ^ (-2 + 9 / 4 * β) := by rw [hB0]; linarith
  have hpre : C * (N ^ β * G) ≤ N ^ (7 / 4 * β) := by
    have e : N ^ (β / 2) * (N ^ β * N ^ (β / 4)) = N ^ (7 / 4 * β) := by
      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; ring_nf
    calc C * (N ^ β * G) ≤ N ^ (β / 2) * (N ^ β * G) := mul_le_mul_of_nonneg_right hC hX0
      _ ≤ N ^ (β / 2) * (N ^ β * N ^ (β / 4)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG (Real.rpow_nonneg hNpos.le _))
            (Real.rpow_nonneg hNpos.le _)
      _ = N ^ (7 / 4 * β) := e
  have hq : (100 : ℝ) ≤ N ^ (β / 2) := by
    have hpos : 0 < N ^ (-β / 2) := Real.rpow_pos_of_pos hNpos _
    have hinv : N ^ (β / 2) = (N ^ (-β / 2))⁻¹ := by rw [← Real.rpow_neg hNpos.le]; ring_nf
    rw [hinv, le_inv_comm₀ (by norm_num) hpos]; linarith
  calc uL ≤ C * (N ^ β * G) * B0 := huL
    _ ≤ N ^ (7 / 4 * β) * (4 * N ^ (-2 + 9 / 4 * β)) :=
      mul_le_mul hpre hB hB00 (Real.rpow_nonneg hNpos.le _)
    _ ≤ N ^ (7 / 4 * β) * (N ^ (β / 2) * N ^ (-2 + 9 / 4 * β)) := by
        refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hNpos.le _))
            (Real.rpow_nonneg hNpos.le _)
    _ = N ^ (-2 + 9 / 2 * β) := by rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; ring_nf
    _ ≤ N ^ (-2 + 5 * β) := hmono _ _ (by linarith)

/-- When the node of layer `n` is close to the centre, its velocity there is at most
`N n ^ (-2 + 5β)`. -/
theorem vLayer_small_delta_absorbed_ring (T' : TowerData g κc Pr) (Cr : ℝ → ℝ) (n : ℕ)
    (hn1 : 1 ≤ n) (s u : ℝ)
    (hst : T'.StagePDEAtRing Cr n s) (hreal : T'.RealisedAtRing K χ₀ n s)
    (hCg : 0 < Cr (T'.pl.P n).β)
    (hthr : NvlNthrRingOf g K hK Pr (T'.pl.P n).β (Cr (T'.pl.P n).β) χ₀ hχ ≤ T'.pl.N n)
    (hCl : NvlCRingOf g K hK Pr (T'.pl.P n).β (Cr (T'.pl.P n).β) χ₀ hχ *
        Real.log (T'.pl.N n) ^ NvlCRingOf g K hK Pr (T'.pl.P n).β (Cr (T'.pl.P n).β) χ₀ hχ ≤
          T'.pl.N n ^ ((T'.pl.P n).β / 2))
    (hP1 : 1 ≤ T'.gaugeL Cr n) (hGq : T'.gaugeL Cr n ≤ T'.pl.N n ^ ((T'.pl.P n).β / 4))
    (hNq : T'.pl.N n ^ (-(T'.pl.P n).β / 2) ≤ 1e-2)
    (hun : u ∈ Icc (T'.pl.tIn n) s)
    (hdsmall : ‖T'.nodeRel n u‖ ≤ T'.pl.N n ^ (-2 + 9 / 4 * (T'.pl.P n).β)) :
    ‖T'.pl.uL n u 0‖ ≤ T'.pl.N n ^ (-2 + 5 * (T'.pl.P n).β) := by
  have hNP : T'.pl.N n = (T'.pl.P n).N := by
    change (if n = 0 then T'.pl.base.N0 else (T'.pl.P n).N) = _; rw [ite_eq_right (by omega)]
  have hNpos : 0 < T'.pl.N n := by rw [hNP]; exact Real.exp_pos _
  have hN1 : 1 ≤ T'.pl.N n := by
    by_contra hlt
    push Not at hlt
    have h1 : (1 : ℝ) ≤ T'.pl.N n ^ (-(T'.pl.P n).β / 2) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hNpos hlt.le
        (by have := (T'.pl.P n).β_pos; linarith)
    linarith
  have h := vLayer_small_delta_closed_ring K hK χ₀ hχ T' Cr n hn1 s u hst hreal hCg hthr hun hdsmall
  exact vLayer_small_delta_ring_s_asm_6_aux_absorb (T'.pl.N n) (T'.pl.P n).β _ (T'.gaugeL Cr n)
      ‖T'.nodeRel n u‖ ‖T'.pl.uL n u 0‖
    hN1 (T'.pl.P n).β_pos (T'.pl.P n).β_le hCl hP1 hGq hNq (norm_nonneg _) hdsmall h

end Rows
end Tower
end EulerBlowup.Ring
