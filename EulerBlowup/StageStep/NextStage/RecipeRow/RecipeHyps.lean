/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.StageStep.NextStage.ChildLayer.Hypotheses
import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed
import EulerBlowup.Evolution.PDE.BackgroundRows.Propagators
import EulerBlowup.StageStep.NextStage.CentreRows.GrowingNode
import Mathlib.Analysis.Complex.ExponentialBounds

public import EulerBlowup.StageStep.NextStage.RecipeRow.Antecedents

/-!
# The recipe hypotheses of every layer

Row 4 in interval form (`pdeR_row4_interval_form`): in a row context, with the swirl sizes small
and a regular run, every layer satisfies the recipe hypotheses at each time of the stage. The
hypotheses are proved part by part: the regularity of the node background
(`pdeR_row4_interval_form_s_asm_2_aux_K8`), the frames and their growth
(`pdeR_row4_interval_form_s_asm_2_aux_K3`, `pdeR_row4_interval_form_s_asm_2_aux_K6`), the amplitude
bound `growth · thetaSeed ≤ 32 thetaPark`, the dressing hypothesis
(`pdeR_row4_interval_form_s_asm_2_aux_dress`) and the phase hypothesis
(`pdeR_row4_interval_form_s_asm_4_aux_K2`). We also prove the base node row `pdeR_rowBase0` and the
antecedents `RowAnteRing` of the rows for the child along the run (`rowAnteRing_child_along_run`).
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

open PDE
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
  (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts)
  (b : RingBaseParams g) (T T' : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)
    (c : Tower.ControlMember Tower.flatScheme) (t₁ ts : ℝ)
  (m : ℕ)

/-- While the node stays within `R₀ / 2`, the stretching rate `mu` of its background is `C^∞`. -/
theorem pdeR_row4_interval_form_s_asm_2_aux_mu_smooth {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T : Tower.TowerData g κc Pr) (m : ℕ) (w : ℝ)
    (hlt : T.pl.tIn m < w) (h0 : 0 ≤ T.pl.tIn m)
    (hnode : ContDiffOn ℝ ∞ (T.node m) (Icc (T.pl.tIn m) w))
    (hok : ∀ u ∈ Icc (T.pl.tIn m) w, ‖T.node m u‖ ≤ g.R₀ / 2) :
    ContDiffOn ℝ ∞ (T.nbg m w).mu (Icc (T.pl.tIn m) w) := by
  set I : Set ℝ := Icc (T.pl.tIn m) w
  have hU : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hlt
  set D : ℝ → R2 := fun u ↦ derivWithin (T.node m) I u
  have hD : ∀ u ∈ I, HasDerivWithinAt (T.node m) (D u) I u :=
    fun u hu ↦ ((hnode.differentiableOn (by simp)) u hu).hasDerivWithinAt
  have hDC : ContDiffOn ℝ ∞ D I := ((contDiffOn_infty_iff_derivWithin hU).1 hnode).2
  have hr0 := g.r₀_pos; have hRle := g.R₀_le
  have hxc : ∀ u ∈ I, (T.nbg m w).xc u = T.node m u := by
    intro u hu
    change T.node m (max (min u w) (T.pl.tIn m)) + (u - max (min u w) (T.pl.tIn m)) •
        derivWithin (T.node m) (Icc (T.pl.tIn m) w) (max (min u w) (T.pl.tIn m)) = _
    rw [min_eq_left hu.2, max_eq_left hu.1, sub_self, zero_smul, add_zero]
  have hvel : ∀ u ∈ I, nodeVel (T.nbg m w).xc u = D u := by
    intro u hu
    have hd := Tower.TowerData.nbg_mu_eq_aux_clampExt (T.node m) D (T.pl.tIn m) w hlt hD u hu
    change derivWithin (fun s ↦ T.node m (max (min s w) (T.pl.tIn m)) +
        (s - max (min s w) (T.pl.tIn m)) •
      derivWithin (T.node m) (Icc (T.pl.tIn m) w) (max (min s w) (T.pl.tIn m))) (Ici 0) u = _
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 u (Set.mem_Ici.2 (h0.trans hu.1)))
  have hmu : ∀ u ∈ I, (T.nbg m w).mu u = (D u) 1 / (g.r₀ + (T.node m u) 1) := by
    intro u hu
    change (nodeVel (T.nbg m w).xc u) 1 / g.rc (T.nbg m w).xc u = _
    rw [hvel u hu]
    unfold RingGeom.rc
    rw [hxc u hu]
    rfl
  have hden : ∀ u ∈ I, g.r₀ + (T.node m u) 1 ≠ 0 := by
    intro u hu
    have h1 : |T.node m u 1| ≤ ‖T.node m u‖ := by
      have := PiLp.norm_apply_le (T.node m u) 1; rwa [Real.norm_eq_abs] at this
    have := (abs_le.mp (h1.trans (hok u hu))).1
    apply ne_of_gt; linarith
  have hnum : ContDiffOn ℝ ∞ (fun u ↦ (D u) 1) I :=
    (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hDC
  have hdenC : ContDiffOn ℝ ∞ (fun u ↦ g.r₀ + (T.node m u) 1) I :=
    contDiffOn_const.add
      ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hnode)
  exact (hnum.div hdenC hden).congr hmu

/-- Points within `R₀ / 2` have ring radius in `[7 r₀ / 8, 9 r₀ / 8]`. -/
theorem pdeR_row4_interval_form_s_asm_2_aux_rad_band (g : RingGeom) (x : R2) (hx : ‖x‖ ≤ g.R₀ / 2) :
    7 * g.r₀ / 8 ≤ g.rad x ∧ g.rad x ≤ 9 * g.r₀ / 8 := by
  have h1 : |x 1| ≤ ‖x‖ := by
    have h := PiLp.norm_apply_le x 1
    rwa [Real.norm_eq_abs] at h
  have hR := g.R₀_le
  have hab := abs_le.1 (h1.trans hx)
  unfold RingGeom.rad Ring3D.rr
  constructor <;> linarith

/-- In a row context the growth of a parked layer stays within a factor `exp (±2·10⁻⁸)` of its value
at parking. -/
theorem pdeR_row4_interval_form_s_asm_2_aux_growthRatio
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts m)
    (hm1 : 1 ≤ m) :
    ∀ u ∈ Icc (T.pl.t k) ts, 0 < T'.pl.growth m (T'.pl.t m) ∧
      Real.exp (-2e-8) ≤ T'.pl.growth m u / T'.pl.growth m (T'.pl.t m) ∧
      T'.pl.growth m u / T'.pl.growth m (T'.pl.t m) ≤ Real.exp 2e-8 := by
  have hmk : m ≤ k := h.hm
  obtain ⟨⟨_, _, _, _, htk⟩, -⟩ := pdeR_row4_interval_form_s_asm_2_aux_witness (h := h) (hm1 := hm1)
  have hS' : T'.State (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cn k :=
    stateR_transport _ (PDEIface.ofPDE_isLocal g κc Pr K hK χ₀ hχ η b) Cn T T' k
      h.run.1 h.hyps.state
  obtain ⟨tv, -, -, -, -, -, -, hΛ, -⟩ := hS'.2.birth m hm1 hmk
  have hgm : 0 < T'.pl.growth m (T'.pl.t m) := lt_of_lt_of_le (Real.exp_pos _) hΛ
  have htmk : T'.pl.t m ≤ T'.pl.t k :=
    hS'.1.t_mono.monotoneOn (show m ∈ {i | i ≤ k} from hmk) (show k ∈
      {i | i ≤ k} from (le_rfl : k ≤ k)) hmk
  have hNprev : 0 < T'.pl.N (m - 1) := (h.burnin hm1).1
  have hramp : ∀ w, T'.pl.t m ≤ w → T'.pl.ramp m w = 1 := fun w hw ↦ by
    unfold Tower.TowerData.ramp; apply Pr.hw.one
    have hre := h.ramp_in_era hm1
    have hdt : (T'.pl.N (m - 1))⁻¹ ≤ w - T'.pl.tIn m := by linarith
    calc (1 : ℝ) = T'.pl.N (m - 1) * (T'.pl.N (m - 1))⁻¹ := by field_simp
      _ ≤ T'.pl.N (m - 1) * (w - T'.pl.tIn m) := mul_le_mul_of_nonneg_left hdt hNprev.le
  have hseed : 0 < (T'.pl.P m).thetaSeed := by
    unfold Layer.LayerParams.thetaSeed
    exact Real.rpow_pos_of_pos (by unfold Layer.LayerParams.N; exact Real.exp_pos _) _
  have hcne : Tower.TowerData.sgnAmp * (T'.pl.P m).thetaSeed ≠ 0 := by
    unfold Tower.TowerData.sgnAmp; exact mul_ne_zero (by norm_num) hseed.ne'
  have ee : ∀ w, T'.pl.t m ≤ w →
      T'.pl.Theta m w = (Tower.TowerData.sgnAmp * (T'.pl.P m).thetaSeed) * T'.pl.growth m w :=
        fun w hw ↦ by
    simp only [Tower.TowerData.Theta, ite_eq_right (show m ≠ 0 by omega), hramp w hw]; ring
  intro u hu
  have huk' : T'.pl.t k ≤ u := by rw [htk]; exact hu.1
  have hamp := (h.carried u ⟨hu.1, hu.2⟩).1.2.2.2.2.1 m hm1 hmk u ⟨hu.1, le_rfl⟩
  have htmu : T'.pl.t m ≤ u := htmk.trans huk'
  have hratio : T'.pl.Theta m u / T'.pl.Theta m (T'.pl.t m) =
      T'.pl.growth m u / T'.pl.growth m (T'.pl.t m) := by
    grind
  rw [← hratio]
  exact ⟨hgm, hamp.1, hamp.2⟩

/-- Regularity part of the recipe hypotheses for layer `m`: the node background is well formed, the
recipe coefficients and `mu` are `C^∞`, the site coefficients are exact, the growth is positive and
`|imu| ≤ 1`. -/
theorem pdeR_row4_interval_form_s_asm_2_aux_K8
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts m)
    (hm1 : 1 ≤ m) (hreg : T'.RunRegular k t₁)
    (R : Layer.NodeRecipeKin κc (T'.pl.P m).M (T'.nbg m ts)) (hkin : T'.IsKinOnRing m ts R) :
    (T'.nbg m ts).WellFormed ∧
    (ContDiffOn ℝ ∞ R.ad (Icc (T'.pl.tIn m) ts) ∧ ContDiffOn ℝ ∞ R.bd (Icc (T'.pl.tIn m) ts) ∧
      ContDiffOn ℝ ∞ (T'.nbg m ts).mu (Icc (T'.pl.tIn m) ts)) ∧
    Layer.ExactSiteCoeffs (T'.pl.P m) R ∧
    (∀ u ∈ Icc (T'.pl.tIn m) ts, 0 < R.growth u) ∧
    (∀ u ∈ Icc (T'.pl.tIn m) ts, |(T'.nbg m ts).imu u| ≤ 1) := by
  have hmk : m ≤ k := h.hm
  have hmk1 : m ≤ k + 1 := by omega
  obtain ⟨⟨htIn0, htin, hs, hts1, htk⟩, -⟩ :=
    pdeR_row4_interval_form_s_asm_2_aux_witness (h := h) (hm1 := hm1)
  have hlt : T'.pl.tIn m < ts := htin.trans_le hs
  have hNK : T'.NodeKinematics k t₁ := h.run.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWF1 :=
    (nbg_regular_along_run g κc Pr K hK χ₀ hχ η b T T' k c βnext Λnext aPrevNext t₁ h.run
        hreg m hm1 hmk1
    (hlt.trans_le hts1)).1
  have hnodeD : ∀ u ∈ Icc (T'.pl.tIn m) t₁,
      DifferentiableWithinAt ℝ (T'.node m) (Icc (T'.pl.tIn m) t₁) u :=
    fun u hu ↦ (hNK.nodes m hmk1 u hu (htIn0.trans hu.1)).differentiableWithinAt
  have hwf : (T'.nbg m ts).WellFormed :=
    pdeR_row4_interval_form_s_asm_2_aux_wf_restrict _ _ _ _ hts1 hlt hnodeD hWF1
  have hexact : Layer.ExactSiteCoeffs (T'.pl.P m) R := hkin.exact
  have hβ := (T'.pl.P m).β_pos
  have hM : 1 ≤ (T'.pl.P m).M := by
    unfold Layer.LayerParams.M
    have : (0 : ℝ) < 1 / (T'.pl.P m).β ^ 2 := by positivity
    exact Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 this))
  obtain ⟨had, hbd⟩ := pdeR_row4_interval_form_s_asm_2_aux_exact_smooth hwf (T'.pl.P m)
      h.hyps.kpos.ne' hM R hexact
  have hmuS : ContDiffOn ℝ ∞ (T'.nbg m ts).mu (Icc (T'.pl.tIn m) ts) :=
    pdeR_row4_interval_form_s_asm_2_aux_mu_smooth T' m ts hlt htIn0
      ((hreg.nodes m hmk1).mono (Icc_subset_Icc le_rfl hts1)) (fun u hu ↦
        hreg.nodesOK m hmk1 u ⟨hu.1, hu.2.trans hts1⟩)
  have himu : ∀ u ∈ Icc (T'.pl.tIn m) ts, |(T'.nbg m ts).imu u| ≤ 1 := by
    intro u hu
    have hcf := conjFactor_eq_exp_imu K hK χ₀ hχ η b T T' k c βnext Λnext aPrevNext t₁ h.run hreg m
        hmk1 ts ⟨hlt.le, hts1⟩ u hu
    have hr := g.r₀_pos
    obtain ⟨hlo1, hhi1⟩ := pdeR_row4_interval_form_s_asm_2_aux_rad_band g _
        (hreg.nodesOK m hmk1 u ⟨hu.1, hu.2.trans hts1⟩)
    obtain ⟨hlo0, hhi0⟩ := pdeR_row4_interval_form_s_asm_2_aux_rad_band g _
      (hreg.nodesOK m hmk1 (T'.pl.tIn m) ⟨le_rfl, hlt.le.trans hts1⟩)
    have hpos1 : 0 < g.rad (T'.node m u) := by linarith
    have hpos0 : 0 < g.rad (T'.node m (T'.pl.tIn m)) := by linarith
    have hratio_pos : 0 < T'.conjFactor m u := by unfold TowerData.conjFactor; positivity
    have heq : (T'.nbg m ts).imu u = Real.log (T'.conjFactor m u) := by rw [hcf, Real.log_exp]
    rw [heq, abs_le]
    have hup : T'.conjFactor m u ≤ 9 / 7 := by
      unfold TowerData.conjFactor; rw [div_le_div_iff₀ hpos0 (by norm_num : (0 : ℝ) < 7)]; nlinarith
    have hlo : 7 / 9 ≤ T'.conjFactor m u := by
      unfold TowerData.conjFactor; rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 9) hpos0]; nlinarith
    have hexp1 : (9 / 7 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    have hexpm1 : Real.exp (-1) ≤ (7 / 9 : ℝ) := by cega
    constructor
    · have h1 := Real.log_le_log (Real.exp_pos _) (hexpm1.trans hlo)
      rwa [Real.log_exp] at h1
    · have h1 := Real.log_le_log hratio_pos (hup.trans hexp1)
      rwa [Real.log_exp] at h1
  have hgrowth : ∀ u ∈ Icc (T'.pl.tIn m) ts, 0 < R.growth u := by
    have hS' : T'.State (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cn k :=
      stateR_transport _ (PDEIface.ofPDE_isLocal g κc Pr K hK χ₀ hχ η b) Cn T T' k
        h.run.1 h.hyps.state
    obtain ⟨Rk, hkinK, -, KcK, hRHK, -⟩ := (hS'.2.recipes m hm1 hmk).1
    intro u hu
    rw [← (K0h_growth_eq T' m ts R hkin u hu).1]
    by_cases huk : u ≤ T'.pl.t k
    · have hmem : u ∈ Icc (T'.pl.tIn m) (T'.pl.t k) := ⟨hu.1, huk⟩
      rw [(K0h_growth_eq T' m (T'.pl.t k) Rk hkinK u hmem).1]
      exact hRHK.growth_pos u hmem
    · push Not at huk
      have huk' : T.pl.t k ≤ u := by rw [← htk]; exact huk.le
      have hGR := pdeR_row4_interval_form_s_asm_2_aux_growthRatio (h := h) (hm1 := hm1)
      obtain ⟨hgm, hlo, -⟩ := hGR u ⟨huk', hu.2⟩
      have hpos : 0 < T'.pl.growth m u / T'.pl.growth m (T'.pl.t m) :=
        lt_of_lt_of_le (Real.exp_pos _) hlo
      exact (div_pos_iff_of_pos_right hgm).1 hpos
  exact ⟨hwf, ⟨had, hbd, hmuS⟩, hexact, hgrowth, himu⟩

/-- Frame part of the recipe hypotheses: the frames `Phi` are at most `gammaStar` and the recipe
wave vector has `2^(-1/2) ≤ ‖xiN‖ ≤ 6.5 / psi0`. -/
private theorem pdeR_row4_interval_form_s_asm_2_aux_K3
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts m)
    (hm1 : 1 ≤ m) (hH2 : T'.pl.H2m m ts)
    (R : Layer.NodeRecipeKin κc (T'.pl.P m).M (T'.nbg m ts)) (hkin : T'.IsKinOnRing m ts R) :
    (∀ s' ∈ Icc (T'.pl.tIn m) ts, ∀ u ∈ Icc (T'.pl.tIn m) ts, ‖R.Phi u s'‖ ≤
      (T'.pl.P m).gammaStar) ∧
      ∀ u ∈ Icc (T'.pl.tIn m) ts, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN u‖ ∧
      ‖R.xiN u‖ ≤ 6.5 / (T'.pl.P m).psi0 := by
  have _ := h.hm
  exact row2_deform_stretch_ring T' m hm1 ts R hkin hH2
      (TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl m)

/-- Frame-growth part of the recipe hypotheses: from the `H1m` bounds at parking and at `t k`,
`‖Rhat u s'‖ growth s' ≤ 1.1 C exp (2·10⁻⁷) growth u` for `s' ≤ u`. -/
private theorem pdeR_row4_interval_form_s_asm_2_aux_K6
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts m)
    (hm1 : 1 ≤ m) (R : Layer.NodeRecipeKin κc (T'.pl.P m).M (T'.nbg m ts))
    (hkin : T'.IsKinOnRing m ts R)
    (ε : ℝ) (hD : Layer.DressHyp R ε)
    (C : ℝ) (hC : 0 < C) (hCr : 2 * C ≤ (T.pl.P m).gauge (Cr (T.pl.P m).β))
    (hown : T.pl.H1m m C (T.pl.t m))
    (hcert : T.pl.H1m m (1.05 * C) (T.pl.t k)) :
    ∀ s' ∈ Icc (T'.pl.tIn m) ts, ∀ u ∈ Icc (T'.pl.tIn m) ts, s' ≤ u →
      ‖R.Rhat u s'‖ * R.growth s' ≤ 1.1 * C * Real.exp 2e-7 * R.growth u := by
  have hmk : m ≤ k := h.hm
  have hm0 : m ≠ 0 := by omega
  have hA : T.AgreesUpTo T' k := h.run.1
  obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hA.pl
      h.hyps.state.1.t_mono
  have hP : T'.pl.P m = T.pl.P m := (hsc m hmk).2.2.1
  have hNm : T'.pl.N m = (T'.pl.P m).N := by simp [Tower.TowerData.N, hm0]
  have hlog1 : 1 ≤ Real.log (T.pl.P m).N := by
    have h4 := h.logN4 m hm1 (by omega)
    rw [hNm, hP] at h4; linarith
  have hmono : (T.pl.P m).gauge (Cr (T.pl.P m).β) ≤ (T.pl.P m).gauge (Cn (T.pl.P m).β) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (h.hyps.cn _)
  have hCg : 2 * C ≤ (T.pl.P m).gauge (Cn (T.pl.P m).β) := hCr.trans hmono
  have hH1 : T'.pl.H1m m (1.1 * C) ts :=
    (h.carried ts ⟨h.ts_mem.1, le_rfl⟩).1.2.2.1 m hm1 hmk C hC hCg hown hcert
  have hpl : ∀ s' ∈ Icc (T'.pl.tIn m) ts, ∀ u ∈ Icc (T'.pl.tIn m) ts, s' ≤ u →
      ‖T'.pl.Rhat m u s'‖ * T'.pl.growth m s' ≤ 1.1 * C * T'.pl.growth m u :=
    fun s' hs' u hu hsu ↦ hH1 s' hs' u ⟨hsu, hu.2⟩
  exact row3_propagator_ring T' m ts (1.1 * C) ε R hkin hD hpl

/-- Amplitude part of the recipe hypotheses: `growth · thetaSeed ≤ 32 thetaPark` on the step gives
the amplitude bound `AmpBound`. -/
private theorem pdeR_row4_interval_form_s_asm_2_aux_ampBound
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts m)
    (hm1 : 1 ≤ m) (R : Layer.NodeRecipeKin κc (T'.pl.P m).M (T'.nbg m ts))
    (hkin : T'.IsKinOnRing m ts R)
    (hampwin : ∀ u ∈ Icc (T.pl.t k) ts, T'.pl.growth m u * (T'.pl.P m).thetaSeed ≤
      32 * (T'.pl.P m).thetaPark) :
    Layer.AmpBound (T'.pl.P m) R := by
  have hmk : m ≤ k := h.hm
  obtain ⟨⟨_, _, _, _, htk⟩, -⟩ := pdeR_row4_interval_form_s_asm_2_aux_witness (h := h) (hm1 := hm1)
  have hS' : T'.State (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cn k :=
    stateR_transport _ (PDEIface.ofPDE_isLocal g κc Pr K hK χ₀ hχ η b) Cn T T' k
      h.run.1 h.hyps.state
  obtain ⟨Rk, hkinK, hAmpK, -⟩ := (hS'.2.recipes m hm1 hmk).1
  have hGR := pdeR_row4_interval_form_s_asm_2_aux_growthRatio (h := h) (hm1 := hm1)
  intro u hu
  have hu' : u ∈ Icc (T'.pl.tIn m) ts := hu
  rw [← (K0h_growth_eq T' m ts R hkin u hu').1]
  by_cases huk : u ≤ T'.pl.t k
  · have hmem : u ∈ Icc (T'.pl.tIn m) (T'.pl.t k) := ⟨hu'.1, huk⟩
    rw [(K0h_growth_eq T' m (T'.pl.t k) Rk hkinK u hmem).1]
    exact hAmpK u hmem
  · push Not at huk
    have huk' : T.pl.t k ≤ u := by rw [← htk]; exact huk.le
    obtain ⟨hgm, hlo, -⟩ := hGR u ⟨huk', hu'.2⟩
    have hpos : 0 < T'.pl.growth m u := by
      have hp : 0 < T'.pl.growth m u / T'.pl.growth m (T'.pl.t m) :=
        lt_of_lt_of_le (Real.exp_pos _) hlo
      exact (div_pos_iff_of_pos_right hgm).1 hp
    exact ⟨hpos.le, hampwin u ⟨huk', hu'.2⟩⟩

/-- A background with integrated stretching `∫ |mu| ≤ 10⁻⁷` satisfies the dressing hypothesis
`DressHyp` for any `ε` bounding the relative error of `kappaC`; such an `ε` is nonnegative. -/
theorem pdeR_row4_interval_form_s_asm_2_aux_dressHyp_of_exact {κ : ℝ} {M : ℕ} {g : RingGeom}
    {B : Layer.NodeBackground g}
    (R : Layer.NodeRecipeKin κ M B) (hκ : 0 < κ) {ε : ℝ}
    (hex : ∀ t ∈ Icc B.tIn B.τ, R.a t = R.a0 t ∧ κ * R.b t = B.kappaC t * R.b0 t)
    (hkc : ∀ t ∈ Icc B.tIn B.τ, |B.kappaC t / κ - 1| ≤ ε)
    (hmuC : ContinuousOn B.mu (Icc B.tIn B.τ)) (hτ : B.tIn ≤ B.τ)
    (hmuS : ∫ t in B.tIn..B.τ, |B.mu t| ≤ 1e-7) : Layer.DressHyp R ε :=
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hkc B.tIn (left_mem_Icc.2 hτ))
  { εring_nonneg := hε
    dress_a := fun t ht ↦ ⟨0, by simpa using hε, by rw [(hex t ht).1]; ring⟩
    dress_b := fun t ht ↦ by grind
    mu_int := hmuC.intervalIntegrable_of_Icc hτ
    mu_cont := hmuC
    mu_small := hmuS }

/-- The accumulated stretching is at most the integral of `|mu|` over the whole background. -/
theorem pdeR_row4_interval_form_s_asm_2_aux_imu_abs_le_small {g : RingGeom}
    (B : Layer.NodeBackground g)
    (hmuC : ContinuousOn B.mu (Icc B.tIn B.τ)) (t : ℝ) (ht : t ∈ Icc B.tIn B.τ) :
    |B.imu t| ≤ ∫ s in B.tIn..B.τ, |B.mu s| := by
  unfold Layer.NodeBackground.imu
  have h1 : |∫ s in B.tIn..t, B.mu s| ≤ ∫ s in B.tIn..t, |B.mu s| :=
    intervalIntegral.abs_integral_le_integral_abs ht.1
  have hca : ContinuousOn (fun s ↦ |B.mu s|) (Icc B.tIn B.τ) := hmuC.abs
  have hi1 : IntervalIntegrable (fun s ↦ |B.mu s|) volume B.tIn t :=
    (hca.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
  have hi2 : IntervalIntegrable (fun s ↦ |B.mu s|) volume t B.τ :=
    (hca.mono (Icc_subset_Icc ht.1 le_rfl)).intervalIntegrable_of_Icc ht.2
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have : 0 ≤ ∫ s in t..B.τ, |B.mu s| := intervalIntegral.integral_nonneg ht.2 fun s _ ↦ abs_nonneg _
  linarith

/-- A bound `∫ |mu| ≤ M` bounds the accumulated stretching by `M` at every time. -/
theorem pdeR_row4_interval_form_s_asm_2_aux_imu_abs_le_of {g : RingGeom}
    (B : Layer.NodeBackground g)
    (hmuC : ContinuousOn B.mu (Icc B.tIn B.τ)) {M : ℝ} (hmuS : ∫ s in B.tIn..B.τ, |B.mu s| ≤ M) :
    ∀ t ∈ Icc B.tIn B.τ, |B.imu t| ≤ M :=
  fun t ht ↦ (pdeR_row4_interval_form_s_asm_2_aux_imu_abs_le_small B hmuC t ht).trans hmuS

/-- With the base conditions and a small node, the effective buoyancy `kappaC` at the node is within
`10⁻⁶` of `κc · conjFactor`, in relative terms. -/
theorem pdeR_row4_interval_form_s_asm_2_aux_kc_pointwise (T' : TowerData g κc Pr) {Cg : ℝ → ℝ}
    {b' : RingBaseParams g} (hB : T'.BaseOKRing Cg b')
    (l : ℕ) (u : ℝ) (hlu : T'.pl.tIn l ≤ u) (hok : ‖T'.node l u‖ ≤ g.R₀ / 2)
    (ε₁ S : ℝ) (hε₁ : 0 ≤ ε₁) (hS0 : 0 ≤ S)
    (hsite : ‖T'.xc u‖ ≤ ε₁) (hnode : ‖T'.nodeRel l u‖ ≤ ε₁)
    (hθ : ∑ i ∈ Finset.range l, |T'.pl.θL i u (T'.nodeRel l u)| ≤ S)
    (hcf : 0 < T'.conjFactor l u ∧ |Real.log (T'.conjFactor l u)| ≤ 1e-7)
    (hsmall : 12 * ε₁ / g.r₀ + S / b'.Gbar0 ≤ 5e-7) :
    |(T'.nbg l u).kappaC u / (κc * T'.conjFactor l u) - 1| ≤ 1e-6 := by
  obtain ⟨-, -, hkap⟩ := pdeR_row4_interval_form_s_asm_2_aux_kc_read T' l u hlu
  have hr0 := g.r₀_pos
  have hG0 := b'.Gbar0_pos
  have hGval : T'.GamFlat l u (T'.nodeRel l u) = b'.Gbar0 + ∑ i ∈ Finset.range l,
      T'.pl.θL i u (T'.nodeRel l u) := by
    have hnd : T'.xc u + T'.nodeRel l u = T'.node l u := by
      change T'.xc u + (T'.node l u - T'.xc u) = T'.node l u; abel
    have hΓ : T'.GamBarS u (T'.nodeRel l u) = b'.Gbar0 := by
      change T'.GamBar (T'.xc u + T'.nodeRel l u) = b'.Gbar0
      rw [hnd, hB.GamBar_eq]
      change b'.Gbar0 * b'.η ‖T'.node l u‖ = b'.Gbar0
      rw [b'.η_one _ hok, mul_one]
    simp only [Tower.TowerData.GamFlat, hΓ]
  set Sθ : ℝ := ∑ i ∈ Finset.range l, T'.pl.θL i u (T'.nodeRel l u)
  set n₁ : ℝ := (T'.node l u) 1
  have hSθb : |Sθ| ≤ S := (Finset.abs_sum_le_sum_abs _ _).trans hθ
  have hn₁b : |n₁| ≤ 2 * ε₁ := by
    have h1 : |n₁| ≤ ‖T'.node l u‖ := by
      have := PiLp.norm_apply_le (T'.node l u) 1
      rw [Real.norm_eq_abs] at this; exact this
    have h2 : ‖T'.node l u‖ ≤ ‖T'.xc u‖ + ‖T'.nodeRel l u‖ := by
      have : T'.node l u = T'.xc u + T'.nodeRel l u := by
        change T'.node l u = T'.xc u + (T'.node l u - T'.xc u); abel
      rw [this]; exact norm_add_le _ _
    linarith
  set a : ℝ := Sθ / b'.Gbar0 with ha
  set s : ℝ := n₁ / g.r₀ with hs
  set c : ℝ := -Real.log (T'.conjFactor l u) with hc
  have hden : g.r₀ + n₁ ≠ 0 := by
    have := (abs_le.mp hn₁b).1
    have : 12 * ε₁ / g.r₀ ≤ 5e-7 := by
      have : 0 ≤ S / b'.Gbar0 := by positivity
      linarith
    have : 12 * ε₁ ≤ 5e-7 * g.r₀ := by rwa [div_le_iff₀ hr0] at this
    apply ne_of_gt; linarith
  have hκ : κc = 2 * b'.Gbar0 / g.r₀ ^ 3 := by rw [hB.kapC_eq]; rfl
  have hcfinv : (T'.conjFactor l u)⁻¹ = Real.exp c := by cas
  have hid : (T'.nbg l u).kappaC u / (κc * T'.conjFactor l u) =
      (1 + a) * ((1 + s) ^ 3)⁻¹ * Real.exp c := by
    rw [div_mul_eq_div_div, div_eq_mul_inv _ (T'.conjFactor l u), hcfinv, hkap, hGval, hκ, ha, hs]
    have h1s : 1 + n₁ / g.r₀ = (g.r₀ + n₁) / g.r₀ := by field_simp
    rw [h1s, div_pow]
    field_simp
  rw [hid]
  refine nbg_kappaC_close_ring_aux_scalar a s c (S / b'.Gbar0) (2 * ε₁ / g.r₀) ?_ ?_
    (by rw [hc, abs_neg]; exact hcf.2) ?_ (by positivity) (by positivity)
  · rw [ha, abs_div, abs_of_pos hG0]; exact div_le_div_of_nonneg_right hSθb hG0.le
  · rw [hs, abs_div, abs_of_pos hr0]; exact div_le_div_of_nonneg_right hn₁b hr0.le
  · have : 6 * (2 * ε₁ / g.r₀) + S / b'.Gbar0 = 12 * ε₁ / g.r₀ + S / b'.Gbar0 := by ring
    rw [this]; exact hsmall

/-- Removes a conjugation factor `c = exp i` with `|i| ≤ 10⁻⁷`: a relative error `10⁻⁶` against
`κ c` becomes `1.2·10⁻⁶` against `κ`. -/
theorem pdeR_row4_interval_form_s_asm_2_aux_unconj (X κ c i : ℝ) (hκ : 0 < κ) (hc : c = Real.exp i)
    (hi : |i| ≤ 1e-7)
    (h : |X / (κ * c) - 1| ≤ 1e-6) : |X / κ - 1| ≤ 1.2e-6 := by
  have hcpos : 0 < c := by rw [hc]; exact Real.exp_pos _
  have hi' := abs_le.1 hi
  have hc_up : c ≤ 1 + 1.1e-7 := by
    have h1 := Real.abs_exp_sub_one_sub_id_le (x := i) (by have := abs_nonneg i; linarith [hi])
    have h2 := (abs_le.1 h1).2
    have hx2 : i ^ 2 ≤ 1e-14 := by nlinarith
    rw [hc]; nlinarith [h2, hi'.2, hx2]
  have hc_lo : 1 - 1e-7 ≤ c := by
    rw [hc]; have := Real.add_one_le_exp i; linarith [hi'.1]
  have hq := abs_le.1 h
  have hXk : X / κ = (X / (κ * c)) * c := by field_simp
  rw [hXk]
  set q := X / (κ * c)
  rw [abs_le]
  constructor
  · nlinarith [hq.1, hc_lo, hcpos]
  · nlinarith [hq.2, hc_up, hcpos, hq.1]

/-- Dressing part of the recipe hypotheses: the recipe of layer `m` satisfies `DressHyp` with
`ε = 1.2·10⁻⁶`, given the smallness of the swirl sizes against `Gbar0`. -/
private theorem pdeR_row4_interval_form_s_asm_2_aux_dress
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts m)
    (hm1 : 1 ≤ m) (R : Layer.NodeRecipeKin κc (T'.pl.P m).M (T'.nbg m ts))
    (hkin : T'.IsKinOnRing m ts R)
    (hmuS : ∫ t in (T'.nbg m ts).tIn..(T'.nbg m ts).τ, |(T'.nbg m ts).mu t| ≤ 1e-7)
    (hthrκP : 12 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 +
      T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m) / g.r₀ +
        (T'.pl.base.A0 * (2 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1) +
          T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m) +
          ∑ i ∈ Finset.Icc 1 k, |CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ 0| *
            Real.log (T'.pl.P i).N ^ |CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ
              0| * (T'.pl.P i).thetaPark) / b.Gbar0 ≤ 5e-7)
    (hreg : T'.RunRegular k t₁) :
    Layer.DressHyp R 1.2e-6 := by
  have hmk : m ≤ k := h.hm
  have hmk1 : m ≤ k + 1 := by omega
  obtain ⟨⟨htIn0, htin, hs, hts1, _⟩, -⟩ :=
    pdeR_row4_interval_form_s_asm_2_aux_witness (h := h) (hm1 := hm1)
  have hlt : T'.pl.tIn m < ts := htin.trans_le hs
  have hNK : T'.NodeKinematics k t₁ := h.run.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hψsm := h.run.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hB' := h.baseRun
  have hexact : Layer.ExactSiteCoeffs (T'.pl.P m) R := hkin.exact
  have hmuC : ContinuousOn (T'.nbg m ts).mu (Icc (T'.pl.tIn m) ts) :=
    (pdeR_row4_interval_form_s_asm_2_aux_mu_smooth T' m ts hlt htIn0
      ((hreg.nodes m hmk1).mono (Icc_subset_Icc le_rfl hts1)) (fun u hu ↦
        hreg.nodesOK m hmk1 u ⟨hu.1, hu.2.trans hts1⟩)).continuousOn
  obtain ⟨D1, hD1⟩ : ∃ D1 : ℝ, D1 = T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 := ⟨_, rfl⟩
  obtain ⟨Dm, hDm⟩ : ∃ Dm : ℝ, Dm = T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m := ⟨_, rfl⟩
  have hcar := h.carried ts ⟨h.ts_mem.1, le_rfl⟩
  have hdTot : T'.dTot 0 ts ≤ D1 := by rw [hD1]; exact hcar.2.2.2.2.2.2.1
  have hxcont : ContinuousOn T'.xcDot (Icc 0 t₁) := hNK.centre_cont
  have hdmono : ∀ a b', 0 ≤ a → a ≤ b' → b' ≤ t₁ → T'.dTot 0 a ≤ T'.dTot 0 b' := by
    intro a b' h0 hab hb
    unfold Tower.TowerData.dTot
    refine intervalIntegral.integral_mono_interval le_rfl h0 hab ?_ ?_
    · exact Filter.Eventually.of_forall fun x ↦ norm_nonneg _
    · exact (hxcont.norm.mono
          ((Set.uIcc_of_le (h0.trans hab)).subset.trans
            (Icc_subset_Icc_right hb))).intervalIntegrable
  have hdTotv : ∀ v ∈ Icc (0 : ℝ) ts, T'.dTot 0 v ≤ D1 :=
    fun v hv ↦ (hdmono v ts hv.1 hv.2 hts1).trans hdTot
  have hsiteD : ∀ v ∈ Icc (0 : ℝ) ts, ‖T'.xc v‖ ≤ D1 := by
    intro v hv
    have hC1 : ContDiffOn ℝ 1 T'.xc (Icc 0 v) :=
      (hreg.site.of_le (by simp)).mono (Icc_subset_Icc_right (hv.2.trans hts1))
    exact (site_within_dTot T' v hv.1 hB'.xc_zero hC1).1.trans (hdTotv v hv)
  obtain ⟨rA, hrA⟩ : ∃ rA : ℕ → ℝ, rA = fun i ↦
      |CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ 0| *
      Real.log (T'.pl.P i).N ^ |CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ 0| *
        (T'.pl.P i).thetaPark := ⟨_, rfl⟩
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = T'.pl.base.A0 * (2 * D1 + Dm) + ∑ i ∈ Finset.Icc 1 k,
      rA i := ⟨_, rfl⟩
  have hsmall : 12 * (D1 + Dm) / g.r₀ + S / b.Gbar0 ≤ 5e-7 := by grind
  have hrAall : ∀ i ∈ Finset.Icc 1 k, 0 ≤ rA i := by
    intro i hi
    have hi' := Finset.mem_Icc.1 hi
    have hlog : 0 ≤ Real.log (T'.pl.P i).N := by
      have hNi : T'.pl.N i = (T'.pl.P i).N := by simp [Tower.TowerData.N, show i ≠ 0 by omega]
      have h4 := h.logN4 i hi'.1 (by omega)
      rw [hNi] at h4; linarith
    have hθp : 0 < (T'.pl.P i).thetaPark := by
      unfold Layer.LayerParams.thetaPark; exact Real.rpow_pos_of_pos
          (by unfold Layer.LayerParams.N; exact Real.exp_pos _) _
    rw [hrA]
    exact mul_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hlog _)) hθp.le
  have hrA0 : ∀ i, 1 ≤ i → i < m → 0 ≤ rA i := fun i hi1 him ↦
    hrAall i (Finset.mem_Icc.2 ⟨hi1, by omega⟩)
  have hkcu : ∀ u ∈ Icc (T'.pl.tIn m) ts, |(T'.nbg m ts).kappaC u / κc - 1| ≤ 1.2e-6 := by
    intro u hu'
    have hu0 : u ∈ Icc (0 : ℝ) ts := ⟨htIn0.trans hu'.1, hu'.2⟩
    have hut : u ≤ t₁ := hu'.2.trans hts1
    have hdistm : ‖T'.nodeRel m u‖ ≤ Dm := by rw [hDm]; exact (hcar.2.1 m hm1 hmk).dist u hu'
    have hD10 : 0 ≤ D1 := (norm_nonneg _).trans (hsiteD u hu0)
    have hDm0 : 0 ≤ Dm := (norm_nonneg _).trans hdistm
    have hsite : ‖T'.xc u‖ ≤ D1 + Dm := by linarith [hsiteD u hu0]
    have hbase : ∀ x : R2, |T'.pl.θL 0 u x| ≤ T'.pl.base.A0 * (‖x‖ + D1) := fun x ↦
      (theta0_at_site_le T' hB' t₁ hψsm.continuousOn hxcont u ⟨hu0.1, hut⟩ x).trans
        (mul_le_mul_of_nonneg_left (by linarith [hdTotv u hu0]) (by linarith [T'.pl.base.A0_ge]))
    have hpark : ∀ i, 1 ≤ i → i < m → ∀ x : R2, |T'.pl.θL i u x| ≤ rA i := by
      intro i hi1 him x
      obtain ⟨R', _, tv, hOut, -, -, hθL, -, -, -⟩ := (h.lower.1 i hi1 him).2.2
      obtain ⟨Ri, _, -, Kci, hRHi, -⟩ := (h.lower.1 i hi1 him).1
      have htIni : T'.pl.tIn i ≤ u := (hreg.tIn_mono i m him.le hmk1).trans hu'.1
      have huI : u ∈ Icc (T'.pl.tIn i) ts := ⟨htIni, hu'.2⟩
      rw [hθL u huI x]
      have hsz := hOut.size_gam 0 u huI
      simp only [Nat.cast_zero, Real.rpow_zero, mul_one] at hsz
      set C0 : ℝ := CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ 0
      set r : ℝ := C0 * Real.log (T'.pl.P i).N ^ C0 * (T'.pl.P i).thetaPark
      have hlog : 0 ≤ Real.log (T'.pl.P i).N := by
        have he := hRHi.gauge.N_ge
        exact Real.log_nonneg (le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) he)
      have hθp : 0 < (T'.pl.P i).thetaPark := by
        unfold Layer.LayerParams.thetaPark; exact Real.rpow_pos_of_pos
            (by unfold Layer.LayerParams.N; exact Real.exp_pos _) _
      have hr_le : max r 0 ≤ rA i := by
        refine max_le ?_ (hrA0 i hi1 him)
        rw [hrA]
        change C0 * Real.log (T'.pl.P i).N ^ C0 * (T'.pl.P i).thetaPark ≤
            |C0| * Real.log (T'.pl.P i).N ^ |C0| * (T'.pl.P i).thetaPark
        rcases le_or_gt 0 C0 with hc | hc
        · rw [abs_of_nonneg hc]
        · have h1 : C0 * Real.log (T'.pl.P i).N ^ C0 * (T'.pl.P i).thetaPark ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonpos_of_nonneg hc.le (Real.rpow_nonneg hlog _)) hθp.le
          have h2 : 0 ≤ |C0| * Real.log (T'.pl.P i).N ^ |C0| * (T'.pl.P i).thetaPark :=
            mul_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hlog _)) hθp.le
          linarith
      have hsz' : Analysis.cnorm 0 (Layer.gamLayer Pr (T'.pl.P i) R' (T'.pl.N (i - 1)) u) ≤
          ENNReal.ofReal (max r 0) :=
        hsz.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
      have h := Analysis.abs_iterPartial_le_of_cnorm_le (le_max_right _ _) hsz' [] (by simp)
          (x - T'.nodeRel i u)
      exact h.trans hr_le
    have hSsum0 : 0 ≤ ∑ i ∈ Finset.Icc 1 k, rA i := Finset.sum_nonneg hrAall
    have hS0 : 0 ≤ S := by
      have : 0 ≤ T'.pl.base.A0 * (2 * D1 + Dm) :=
        mul_nonneg (by linarith [T'.pl.base.A0_ge]) (by linarith)
      rw [hSdef]; linarith
    have hsumθ : ∑ i ∈ Finset.range m, |T'.pl.θL i u (T'.nodeRel m u)| ≤ S := by
      rw [hSdef, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      have h0 : |T'.pl.θL 0 u (T'.nodeRel m u)| ≤ T'.pl.base.A0 * (2 * D1 + Dm) := by
        refine (hbase _).trans (mul_le_mul_of_nonneg_left ?_ (by linarith [T'.pl.base.A0_ge]))
        linarith
      have h1 : ∑ i ∈ Finset.Ico (0 + 1) m, |T'.pl.θL i u (T'.nodeRel m u)| ≤
          ∑ i ∈ Finset.Icc 1 k, rA i := by
        have hsub : Finset.Ico 1 m ⊆ Finset.Icc 1 k := by grind
        calc ∑ i ∈ Finset.Ico (0 + 1) m, |T'.pl.θL i u (T'.nodeRel m u)| ≤
              ∑ i ∈ Finset.Ico 1 m, rA i :=
              Finset.sum_le_sum fun i hi ↦ by grind
          _ ≤ ∑ i ∈ Finset.Icc 1 k, rA i :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ ↦ hrAall i hi
      linarith
    have hconj := conjFactor_eq_exp_imu K hK χ₀ hχ η b T T' k c βnext Λnext aPrevNext t₁ h.run hreg
        m hmk1 ts ⟨hlt.le, hts1⟩ u hu'
    have himu7 : |(T'.nbg m ts).imu u| ≤ 1e-7 :=
      pdeR_row4_interval_form_s_asm_2_aux_imu_abs_le_of (T'.nbg m ts) hmuC hmuS u hu'
    have hcf : 0 < T'.conjFactor m u ∧ |Real.log (T'.conjFactor m u)| ≤ 1e-7 := by
      rw [hconj, Real.log_exp]; exact ⟨Real.exp_pos _, himu7⟩
    have hpt := pdeR_row4_interval_form_s_asm_2_aux_kc_pointwise T' hB' m u hu'.1
        (hreg.nodesOK m hmk1 u ⟨hu'.1, hut⟩)
      (D1 + Dm) S (by linarith) hS0 hsite (by linarith [hdistm]) hsumθ hcf hsmall
    have hread : (T'.nbg m ts).kappaC u = (T'.nbg m u).kappaC u := by
      rw [nbg_kappaC_close_ring_aux_read T' m ts u hu',
          (pdeR_row4_interval_form_s_asm_2_aux_kc_read T' m u hu'.1).2.2]
    rw [hread]
    exact pdeR_row4_interval_form_s_asm_2_aux_unconj _ κc _ _ h.hyps.kpos hconj himu7 hpt
  exact pdeR_row4_interval_form_s_asm_2_aux_dressHyp_of_exact R h.hyps.kpos
      hexact hkcu hmuC
    hlt.le hmuS

/-- The phase hypothesis with `ℓ' ≤ ell0Ring` puts the phase in the regime `PhaseRegimeRing`. -/
theorem pdeR_row4_interval_form_s_asm_4_aux_regime (rg : RingGeom) (X : R2 → ℝ)
    (M : ℕ) (γ CX ℓ' : ℝ)
    (hX : Layer.PhaseHypRing X M γ CX ℓ') (hγ : 1 ≤ γ) (hCX : 0 < CX) (hℓ : 0 < ℓ')
    (hℓle : ℓ' ≤ Layer.ell0Ring rg γ CX) :
    Layer.PhaseRegimeRing rg X M γ CX ℓ' := by
  exact ⟨hX, hγ, hCX, hℓ, hℓle⟩

/-- For `8 γ² ℓ ≤ 1` and `CX γ ℓ ≤ 2^(-1/2) - 1/3`, the scale `γ ℓ` is positive and below
`ell0Ring`. -/
theorem pdeR_row4_interval_form_s_asm_4_aux_ell_le (rg : RingGeom) (γ CX ℓ : ℝ) (hγ : 1 ≤ γ)
    (hCX : 0 < CX) (hℓ : 0 < ℓ)
    (h8 : 8 * γ ^ 2 * ℓ ≤ 1) (hsmall : CX * (γ * ℓ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) - 1 / 3) :
    0 < γ * ℓ ∧ γ * ℓ ≤ Layer.ell0Ring rg γ CX := by
  have hγ0 : 0 < γ := lt_of_lt_of_le one_pos hγ
  have hγℓ : 0 < γ * ℓ := mul_pos hγ0 hℓ
  have h1 : γ * ℓ ≤ γ ^ 2 * ℓ := by nlinarith
  refine ⟨hγℓ, ?_⟩
  unfold Layer.ell0Ring
  refine le_min (by linarith) (le_min ?_ ?_)
  · linarith [rg.one_le_R₀]
  · rw [le_div_iff₀ hCX, mul_comm]
    exact hsmall

/-- A `cnormOn` bound on a component of `U` bounds each velocity jet `vjet U m p q` with
`p + q ≤ i`. -/
private theorem pdeR_row4_interval_form_s_asm_4_aux_vjet_of_cnormOn (S : Set R2)
    (h0 : (0 : R2) ∈ S) (i : ℕ)
    (U : R2 → R2) (P : ℝ)
    (hP : 0 ≤ P) (m : Fin 2) (h : Analysis.cnormOn S i (fun x ↦ U x m) ≤ ENNReal.ofReal P)
    (p q : ℕ) (hpq : p + q ≤ i) : |Analysis.vjet U m p q| ≤ P := by
  unfold Analysis.vjet Analysis.mixedPartial
  set w := List.replicate p (0 : Fin 2) ++ List.replicate q (1 : Fin 2)
  have hw : w.length ≤ i := by simp [w, hpq]
  have h1 : (‖iteratedPartialDeriv w (fun x ↦ U x m) 0‖₊ : ENNReal) ≤
      Analysis.cnormOn S i (fun x ↦ U x m) := by
    unfold Analysis.cnormOn
    exact le_iSup₂_of_le w hw (le_iSup₂_of_le 0 h0 le_rfl)
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h1.trans h)
  rw [ENNReal.toReal_ofReal hP] at h2
  simpa only [ENNReal.coe_toReal, coe_nnNorm, Real.norm_eq_abs] using h2

/-- Jet bounds `|vjet U m p q| ≤ P` give `hnormV i U ≤ (i + 1) P`. -/
theorem pdeR_row4_interval_form_s_asm_4_aux_hnormV_of_vjet (i : ℕ) (U : R2 → R2)
    (P : ℝ) (hP : 0 ≤ P)
    (hv : ∀ (m : Fin 2) (p q : ℕ), p + q ≤ i → |Analysis.vjet U m p q| ≤ P) :
      Layer.hnormV i U ≤ (i + 1) * P := by
  have hiP : 0 ≤ ((i : ℝ) + 1) * P := by positivity
  have hsum : ∀ (m : Fin 2), ∀ x ∈ Metric.closedBall (0 : R2) 1,
      |∑ p ∈ Finset.range (i + 1), Analysis.vjet U m p (i - p) * (x 0) ^ p * (x 1) ^ (i - p) /
        ((Nat.factorial p : ℝ) * (Nat.factorial (i - p) : ℝ))| ≤ (i + 1) * P := by
    intro m x hx
    have hxn : ‖x‖ ≤ 1 := by simpa using hx
    have hx0 : |x 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x 0).trans hxn
    have hx1 : |x 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x 1).trans hxn
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ p ∈ Finset.range (i + 1),
        |Analysis.vjet U m p (i - p) * (x 0) ^ p * (x 1) ^ (i - p) /
          ((Nat.factorial p : ℝ) * (Nat.factorial (i - p) : ℝ))| ≤ P := by
      intro p hp
      have hpi : p + (i - p) ≤ i := by grind
      have hvp := hv m p (i - p) hpi
      have hf : (1 : ℝ) ≤ (Nat.factorial p : ℝ) * (Nat.factorial (i - p) : ℝ) := by
        have h1 : (1 : ℝ) ≤ Nat.factorial p := by exact_mod_cast Nat.factorial_pos p
        have h2 : (1 : ℝ) ≤ Nat.factorial (i - p) := by exact_mod_cast Nat.factorial_pos (i - p)
        nlinarith
      have hfpos : (0 : ℝ) < (Nat.factorial p : ℝ) * (Nat.factorial (i - p) : ℝ) := by linarith
      rw [abs_div, abs_of_pos hfpos, div_le_iff₀ hfpos, abs_mul, abs_mul, abs_pow, abs_pow]
      have ha : |x 0| ^ p ≤ 1 := pow_le_one₀ (abs_nonneg _) hx0
      have hb : |x 1| ^ (i - p) ≤ 1 := pow_le_one₀ (abs_nonneg _) hx1
      calc |Analysis.vjet U m p (i - p)| * |x 0| ^ p * |x 1| ^ (i - p) ≤ P * 1 * 1 := by
            gcongr
        _ ≤ P * ((Nat.factorial p : ℝ) * (Nat.factorial (i - p) : ℝ)) := by nlinarith
    calc ∑ p ∈ Finset.range (i + 1), |Analysis.vjet U m p (i - p) * (x 0) ^ p * (x 1) ^ (i - p) /
          ((Nat.factorial p : ℝ) * (Nat.factorial (i - p) : ℝ))|
        ≤ ∑ _ ∈ Finset.range (i + 1), P := Finset.sum_le_sum hterm
      _ = (i + 1) * P := by simp
  unfold Layer.hnormV
  refine max_le ?_ ?_
  · refine Real.sSup_le ?_ hiP
    rintro _ ⟨x, hx, rfl⟩
    have := hsum 0 x hx
    simpa [Analysis.velHomog] using this
  · refine Real.sSup_le ?_ hiP
    rintro _ ⟨x, hx, rfl⟩
    have := hsum 1 x hx
    simpa [Analysis.velHomog] using this

/-- Velocity rows `cnormOn ≤ P^(n+1)` on the life of the background give the hypothesis
`KinBoundsHypRing` with constant `(M + 1) P^(M+1)`. -/
theorem pdeR_row4_interval_form_s_asm_4_aux_L43_of_rows {κ : ℝ} {B : Layer.NodeBackground g} {M : ℕ}
    (R : Layer.NodeRecipeKin κ M B) (γ P Te : ℝ) (hwf : B.WellFormed)
    (hdef : ∀ s ∈ Icc B.tIn B.τ, ∀ t ∈ Icc B.tIn B.τ, ‖R.Phi t s‖ ≤ γ) (hγ : 1 ≤ γ) (hP : 1 ≤ P)
    (S : ℝ → Set R2) (hS0 : ∀ t ∈ Icc B.tIn B.τ, (0 : R2) ∈ S t)
    (hU : ∀ t ∈ Icc B.tIn B.τ, ∀ n ≤ M, ∀ i : Fin 2,
      Analysis.cnormOn (S t) n (fun x ↦ B.U t x i) ≤ ENNReal.ofReal (P ^ (n + 1)))
    (hera : B.τ - B.tIn ≤ Te) :
    Layer.KinBoundsHypRing R γ (((M : ℝ) + 1) * P ^ (M + 1)) Te := by
  have hbig : ∀ i : ℕ, i ≤ M → ((i : ℝ) + 1) * P ^ (i + 1) ≤ ((M : ℝ) + 1) * P ^ (M + 1) := by
    intro i hi
    have h1 : (i : ℝ) + 1 ≤ (M : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hi
    exact mul_le_mul h1 (pow_le_pow_right₀ hP (by omega)) (by positivity) (by positivity)
  have hv : ∀ t ∈ Icc B.tIn B.τ, ∀ n ≤ M, ∀ (m : Fin 2) (p q : ℕ), p + q ≤ n →
      |Analysis.vjet (B.U t) m p q| ≤ P ^ (n + 1) :=
    fun t ht n hn m p q hpq ↦
      pdeR_row4_interval_form_s_asm_4_aux_vjet_of_cnormOn (S t) (hS0 t ht) n (B.U t) (P ^ (n + 1))
        (by positivity) m (hU t ht n hn m) p q hpq
  refine ⟨hwf, hdef, hγ, ?_, ?_, ?_, hera⟩
  · intro t ht i _ hi
    have h := pdeR_row4_interval_form_s_asm_4_aux_hnormV_of_vjet i (B.U t) (P ^ (i + 1))
        (by positivity) (hv t ht i hi)
    exact h.trans (hbig i hi)
  · intro t ht m p q _ hpq
    refine (hv t ht (p + q) hpq m p q le_rfl).trans (le_trans ?_ (hbig (p + q) hpq))
    have : (1 : ℝ) ≤ ((p + q : ℕ) : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) (p + q); linarith
    exact le_mul_of_one_le_left (by positivity) this
  · have h1 : (1 : ℝ) ≤ (M : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) M; linarith
    exact one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ hP)

/-- Absorbs the phase constant into the gauge: `C (γ (1 + T) (M + 1) L^(c(M+1)))^e ≤ L ^ Cg` under
the logarithmic condition on `Cg`. -/
theorem pdeR_row4_interval_form_s_asm_4_aux_CX_absorb (C : ℝ) (e : ℕ) (hC1 : 1 ≤ C) (M : ℕ)
    (L γ T c β Cg : ℝ)
    (hL : 3 ≤ L) (hc : 0 ≤ c) (hγ0 : 0 ≤ γ) (hγ : γ ≤ L ^ (8 / β + 4)) (hT0 : 0 ≤ T)
    (hT : 1 + T ≤ L ^ (2 : ℝ))
    (hCg : Real.logb 3 C + (e : ℝ) *
      (Real.logb 3 ((M : ℝ) + 1) + c * ((M : ℝ) + 1) + 8 / β + 6) ≤ Cg) :
    C * (γ * (1 + T) * (((M : ℝ) + 1) * (L ^ c) ^ (M + 1))) ^ e ≤ L ^ Cg := by
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hM1 : (1 : ℝ) ≤ (M : ℝ) + 1 := by have : (0 : ℝ) ≤ M := Nat.cast_nonneg _; linarith
  have hLc : 1 ≤ L ^ c := Real.one_le_rpow hL1 hc
  set P43 : ℝ := ((M : ℝ) + 1) * (L ^ c) ^ (M + 1) with hP43
  have hP43_1 : 1 ≤ P43 := by rw [hP43]; exact one_le_mul_of_one_le_of_one_le hM1 (one_le_pow₀ hLc)
  have hbase0 : 0 ≤ γ * (1 + T) * P43 := by positivity
  obtain ⟨hC3, hlb⟩ := Tower.chain_pde_layer_gauge_aux_logb _ hC1
  set a₁ := Real.logb 3 C with ha₁
  set a₂ := Real.logb 3 ((M : ℝ) + 1) with ha₂
  have ha₂0 : 0 ≤ a₂ := Real.logb_nonneg (by norm_num) hM1
  have f1 : C ≤ L ^ a₁ := by rw [hC3]; exact Tower.chain_pde_layer_gauge_aux_pow3 L a₁ hL hlb
  have f2 : (M : ℝ) + 1 ≤ L ^ a₂ := by
    obtain ⟨h, -⟩ := Tower.chain_pde_layer_gauge_aux_logb _ hM1
    rw [h]; exact Tower.chain_pde_layer_gauge_aux_pow3 L a₂ hL ha₂0
  have f4 : (L ^ c) ^ (M + 1) = L ^ (c * ((M : ℝ) + 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; push_cast; ring_nf
  have hbase : γ * (1 + T) * P43 ≤ L ^ (8 / β + 4 + 2 + (a₂ + c * ((M : ℝ) + 1))) := by
    have hP : P43 ≤ L ^ (a₂ + c * ((M : ℝ) + 1)) := by
      rw [hP43, f4, Real.rpow_add hL0]
      exact mul_le_mul_of_nonneg_right f2 (Real.rpow_nonneg hL0.le _)
    rw [Real.rpow_add hL0, Real.rpow_add hL0]
    exact mul_le_mul (mul_le_mul hγ hT (by linarith) (Real.rpow_nonneg hL0.le _)) hP
        (by linarith [hP43_1])
      (mul_nonneg (Real.rpow_nonneg hL0.le _) (Real.rpow_nonneg hL0.le _))
  have hpow : (γ * (1 + T) * P43) ^ e ≤ L ^ ((e : ℝ) * (8 / β + 6 + a₂ + c * ((M : ℝ) + 1))) := by
    calc (γ * (1 + T) * P43) ^ e ≤ (L ^ (8 / β + 4 + 2 + (a₂ + c * ((M : ℝ) + 1)))) ^ e :=
          pow_le_pow_left₀ hbase0 hbase e
      _ = L ^ ((e : ℝ) * (8 / β + 6 + a₂ + c * ((M : ℝ) + 1))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; ring_nf
  have hexp : a₁ + (e : ℝ) * (8 / β + 6 + a₂ + c * ((M : ℝ) + 1)) ≤ Cg := by linarith
  calc C * (γ * (1 + T) * P43) ^ e
      ≤ L ^ a₁ * L ^ ((e : ℝ) * (8 / β + 6 + a₂ + c * ((M : ℝ) + 1))) :=
        mul_le_mul f1 hpow (pow_nonneg hbase0 _) (Real.rpow_nonneg hL0.le _)
    _ = L ^ (a₁ + (e : ℝ) * (8 / β + 6 + a₂ + c * ((M : ℝ) + 1))) := by rw [← Real.rpow_add hL0]
    _ ≤ L ^ Cg := Real.rpow_le_rpow_of_exponent_le hL1 hexp

/-- When `CX` is below the gauge, the layer scale `ell` satisfies `8 gammaStar² ell ≤ 1` and the
regime condition, and `M ≥ 1`. -/
theorem pdeR_row4_interval_form_s_asm_4_aux_ell_small (p : Layer.LayerParams) (C N : ℝ)
    (Kc' : ThrConsts) (CX : ℝ)
    (hN : p.N = N) (hA : AbsExplicitRing p.β C N Kc') (hγ : p.gammaStar ≤ p.gauge C)
    (hγ1 : 1 ≤ p.gammaStar)
    (hCX : CX ≤ p.gauge C) :
    8 * p.gammaStar ^ 2 * p.ell ≤ 1 ∧ CX * (p.gammaStar * p.ell) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) -
      1 / 3 ∧ 1 ≤ p.M := by
  have h0 := hA.abs0R
  unfold Tower.gammaStarGauge Tower.gaugeP ell0Ring at h0
  have hG : p.gauge C = Real.log N ^ C := by unfold Layer.LayerParams.gauge; rw [hN]
  have hNpos : 0 < p.N := p.N_pos
  have hℓ : p.ell = N ^ (-(2 * p.β)) := by unfold Layer.LayerParams.ell; rw [hN]
  have hℓ0 : 0 ≤ p.ell := p.ell_pos.le
  rw [hG] at hγ hCX
  have hG0 : 0 < Real.log N ^ C := by linarith
  have h1 : 10 * Real.log N ^ C * N ^ (-(2 * p.β)) ≤
      ((2 : ℝ) ^ (-(1 / 2 : ℝ)) - 1 / 3) / Real.log N ^ C :=
    h0.trans (min_le_right _ _)
  rw [← hℓ, le_div_iff₀ hG0] at h1
  have hγ0 : 0 ≤ p.gammaStar := by linarith
  have h2 : p.gammaStar ^ 2 * p.ell ≤ Real.log N ^ C * Real.log N ^ C * p.ell := by
    have : p.gammaStar ^ 2 ≤ Real.log N ^ C * Real.log N ^ C := by nlinarith
    exact mul_le_mul_of_nonneg_right this hℓ0
  have hc1 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  refine ⟨by nlinarith, ?_, ?_⟩
  · have h3 : CX * (p.gammaStar * p.ell) ≤ Real.log N ^ C * Real.log N ^ C * p.ell := by
      have : CX * p.gammaStar ≤ Real.log N ^ C * Real.log N ^ C := mul_le_mul hCX hγ hγ0 hG0.le
      calc CX * (p.gammaStar * p.ell) = CX * p.gammaStar * p.ell := by ring
        _ ≤ Real.log N ^ C * Real.log N ^ C * p.ell := mul_le_mul_of_nonneg_right this hℓ0
    nlinarith
  · have hβ := p.β_pos
    unfold Layer.LayerParams.M
    exact Nat.one_le_ceil_iff.mpr (by positivity)

/-- Phase part of the recipe hypotheses: there is a constant `CX ∈ (0, gauge]` such that the recipe
phase `R.X t` is in the regime `PhaseRegimeRing` at scale `gammaStar · ell` on the life of layer
`m`. -/
private theorem pdeR_row4_interval_form_s_asm_4_aux_K2
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts m)
    (hm1 : 1 ≤ m)
    (hpsi0 : 0 < T'.pl.psi0 m ∧ T'.pl.psi0 m ≤ 1 / 100 ∧ (T'.pl.P m).gammaStar ≤
      Real.log (T'.pl.N m) ^ (8 / (T'.pl.P m).β + 4))
    (R : Layer.NodeRecipeKin κc (T'.pl.P m).M (T'.nbg m ts))
    (hwf : (T'.nbg m ts).WellFormed)
    (hgeo : ∀ u ∈ Icc (T'.pl.tIn m) ts, Metric.ball (0 : R2) 2 ⊆
      Layer.halfPlaneN g ((T'.nbg m ts).xc u))
    (hera : ts - T'.pl.tIn m ≤ 2 * Real.log (T'.pl.N m))
    (hH2R : (∀ s' ∈ Icc (T'.pl.tIn m) ts, ∀ u ∈ Icc (T'.pl.tIn m) ts, ‖R.Phi u s'‖ ≤
      (T'.pl.P m).gammaStar) ∧
      ∀ u ∈ Icc (T'.pl.tIn m) ts, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN u‖ ∧
      ‖R.xiN u‖ ≤ 6.5 / (T'.pl.P m).psi0)
    (hante : T'.RowAnteRing K hK χ₀ hχ (fun T τ ↦ T.SteerAlongRun η τ) Cr Cn Nrow b k m ts)
    (Ct : ℝ → ℝ)
    (hCt : TaylorRowsRing g κc Pr K hK χ₀ hχ (fun T τ ↦ T.SteerAlongRun η τ) b Cr Ct Nrow)
    (hCgR : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 0 ≤ Ct β ∧ CgLowerR Ct β ≤ Cr β) :
    ∃ CX : ℝ, 0 < CX ∧ CX ≤ (T'.pl.P m).gauge (Cr (T'.pl.P m).β) ∧
      ∀ t ∈ Icc (T'.pl.tIn m) ts,
        Layer.PhaseRegimeRing g (R.X t) (T'.pl.P m).M (T'.pl.P m).gammaStar CX
        ((T'.pl.P m).gammaStar * (T'.pl.P m).ell) := by
  classical
  have hmk : m ≤ k := h.hm
  obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k h.run.1.pl
      h.hyps.state.1.t_mono
  have hPm : T'.pl.P m = T.pl.P m := (hsc m hmk).2.2.1
  have hNm : T'.pl.N m = T.pl.N m := (hsc m hmk).2.2.2.1
  have hβ0 : 0 < (T'.pl.P m).β := (T'.pl.P m).β_pos
  have hβ1 : (T'.pl.P m).β ≤ 1 / 80 := (T'.pl.P m).β_le
  have hCrge : 8 / (T'.pl.P m).β + 4 ≤ Cr (T'.pl.P m).β := h.hyps.cg _ hβ0 hβ1
  have hNmP : T'.pl.N m = (T'.pl.P m).N := by
    unfold Tower.TowerData.N; rw [ite_eq_right (by omega : m ≠ 0)]
  set L : ℝ := Real.log (T'.pl.N m) with hLdef
  have hL4 : 4 ≤ L := h.logN4 m hm1 (hmk.trans (Nat.le_succ k))
  have hL3 : 3 ≤ L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hgk : (T'.pl.P m).gauge (Cr (T'.pl.P m).β) = L ^ Cr (T'.pl.P m).β := by
    unfold Layer.LayerParams.gauge; rw [hLdef, hNmP]
  have hψeq : T'.pl.psi0 m = (T'.pl.P m).psi0 := rfl
  have hγ1 : 1 ≤ (T'.pl.P m).gammaStar := by
    have h1 : 0 < (T'.pl.P m).psi0 := hψeq ▸ hpsi0.1
    have h2 : (T'.pl.P m).psi0 ≤ 1 / 100 := hψeq ▸ hpsi0.2.1
    unfold Layer.LayerParams.gammaStar; rw [le_div_iff₀ h1]; linarith
  have hγ0 : 0 ≤ (T'.pl.P m).gammaStar := by linarith
  have hγlog : (T'.pl.P m).gammaStar ≤ L ^ (8 / (T'.pl.P m).β + 4) := hpsi0.2.2
  have hγgauge : (T'.pl.P m).gammaStar ≤ (T'.pl.P m).gauge (Cr (T'.pl.P m).β) := by
    rw [hgk]; exact hγlog.trans (Real.rpow_le_rpow_of_exponent_le hL1 hCrge)
  have hAbs : AbsExplicitRing (T'.pl.P m).β (Cr (T'.pl.P m).β) (T'.pl.N m) Kc := by
    rw [hPm, hNm]; exact (h.hyps.absRing m hm1 hmk).1
  obtain ⟨hCt0, hCgR'⟩ := hCgR (T'.pl.P m).β hβ0 hβ1
  set P : ℝ := L ^ Ct (T'.pl.P m).β with hPdef
  have hP1 : 1 ≤ P := by rw [hPdef]; exact Real.one_le_rpow hL1 hCt0
  obtain ⟨hC1, hspec⟩ := c43R_spec (T'.pl.P m).β
  have hMeq : (T'.pl.P m).M = Nat.ceil (1 / (T'.pl.P m).β ^ 2) := rfl
  set CX : ℝ := C43R (T'.pl.P m).β * ((T'.pl.P m).gammaStar * (1 + 2 * L) *
      ((((T'.pl.P m).M : ℝ) + 1) * P ^ ((T'.pl.P m).M + 1))) ^ e43R (T'.pl.P m).β with hCXdef
  have hCXpos : 0 < CX := by positivity
  have hCXle : CX ≤ (T'.pl.P m).gauge (Cr (T'.pl.P m).β) := by
    have habsorb := pdeR_row4_interval_form_s_asm_4_aux_CX_absorb (C43R (T'.pl.P m).β)
        (e43R (T'.pl.P m).β) hC1
      (T'.pl.P m).M L (T'.pl.P m).gammaStar (2 * L) (Ct (T'.pl.P m).β) (T'.pl.P m).β
      (Cr (T'.pl.P m).β - 2) hL3 hCt0 hγ0 hγlog (by linarith)
      (by
        have h2 : L ^ (2 : ℝ) = L * L := by cas
        rw [h2]; nlinarith [mul_le_mul_of_nonneg_right hL4 (by linarith : (0 : ℝ) ≤ L)])
      (by
        have h := hCgR'
        unfold CgLowerR at h
        have hM' : ((Nat.ceil (1 / (T'.pl.P m).β ^ 2) : ℕ) : ℝ) = (((T'.pl.P m).M : ℕ) : ℝ) := by
          rw [hMeq]
        rw [hM'] at h
        linarith)
    have hPe : (L ^ Ct (T'.pl.P m).β) = P := by rw [hPdef]
    rw [hPe] at habsorb
    have hfold : C43R (T'.pl.P m).β * ((T'.pl.P m).gammaStar * (1 + 2 * L) *
        ((((T'.pl.P m).M : ℝ) + 1) * P ^ ((T'.pl.P m).M + 1))) ^ e43R (T'.pl.P m).β =
          CX := by rw [hCXdef]
    rw [hfold] at habsorb
    refine habsorb.trans ?_
    rw [hgk]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  obtain ⟨h8, hsmall, hM⟩ :=
    pdeR_row4_interval_form_s_asm_4_aux_ell_small (T'.pl.P m) (Cr (T'.pl.P m).β) (T'.pl.N m) Kc CX
    hNmP.symm hAbs hγgauge hγ1 hCXle
  have hNpos : 0 < (T'.pl.P m).N := (T'.pl.P m).N_pos
  have hell0 : 0 < (T'.pl.P m).ell := (T'.pl.P m).ell_pos
  obtain ⟨hℓpos, hℓle⟩ := pdeR_row4_interval_form_s_asm_4_aux_ell_le g (T'.pl.P m).gammaStar CX
      (T'.pl.P m).ell hγ1 hCXpos hell0 h8 hsmall
  have hℓ1 : (T'.pl.P m).gammaStar * (T'.pl.P m).ell ≤ 1 :=
    hℓle.trans (by unfold Layer.ell0Ring; exact min_le_left _ _)
  have hrows : ∀ u ∈ Icc (T'.pl.tIn m) ts,
      ∀ n ≤ (T'.pl.P m).m0 + 2 + ((T'.pl.P m).M + 1) * (2 * (T'.pl.P m).M + 2),
      (∀ i : Fin 2, Analysis.cnormOn (Metric.ball (0 : R2) 2 ∩
        Layer.halfPlaneN g ((T'.nbg m ts).xc u)) n
          (fun x ↦ (T'.nbg m ts).U u x i) ≤ ENNReal.ofReal (P ^ (n + 1))) ∧
      Analysis.cnormOn (Metric.ball (0 : R2) 2) n ((T'.nbg m ts).Th u) ≤
        ENNReal.ofReal (P ^ (n + 1)) ∧
      Analysis.cnormOn (Metric.ball (0 : R2) 2 ∩ Layer.halfPlaneN g ((T'.nbg m ts).xc u)) n
        ((T'.nbg m ts).Om u) ≤
        ENNReal.ofReal (P ^ (n + 1)) := hCt T' Cn k m ts hante
  have hMle : (T'.pl.P m).M ≤ (T'.pl.P m).m0 + 2 + ((T'.pl.P m).M + 1) *
      (2 * (T'.pl.P m).M + 2) := by nlinarith
  have hS0 : ∀ u ∈ Icc (T'.nbg m ts).tIn (T'.nbg m ts).τ,
      (0 : R2) ∈ Metric.ball (0 : R2) 2 ∩ Layer.halfPlaneN g ((T'.nbg m ts).xc u) := fun u hu ↦
    ⟨Metric.mem_ball_self (by norm_num), hgeo u hu (Metric.mem_ball_self (by norm_num))⟩
  have hdef : ∀ s' ∈ Icc (T'.nbg m ts).tIn (T'.nbg m ts).τ,
      ∀ t ∈ Icc (T'.nbg m ts).tIn (T'.nbg m ts).τ,
      ‖R.Phi t s'‖ ≤ (T'.pl.P m).gammaStar := fun s' hs' t ht ↦ hH2R.1 s' hs' t ht
  have heraB : (T'.nbg m ts).τ - (T'.nbg m ts).tIn ≤ 2 * L := by
    change ts - T'.pl.tIn m ≤ 2 * L; exact hera
  have hL43 := pdeR_row4_interval_form_s_asm_4_aux_L43_of_rows R _ P (2 * L) hwf hdef hγ1 hP1
    (fun u ↦ Metric.ball (0 : R2) 2 ∩ Layer.halfPlaneN g ((T'.nbg m ts).xc u)) hS0
    (fun u hu n hn i ↦ (hrows u hu n (hn.trans hMle)).1 i) heraB
  have hst : ∀ u ∈ Icc (T'.nbg m ts).tIn (T'.nbg m ts).τ,
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN u‖ ∧ ‖R.xiN u‖ ≤ (T'.pl.P m).gammaStar := by
    intro u hu
    obtain ⟨hlo, hhi⟩ := hH2R.2 u hu
    refine ⟨hlo, hhi.trans ?_⟩
    have h1 : 0 < (T'.pl.P m).psi0 := hψeq ▸ hpsi0.1
    unfold Layer.LayerParams.gammaStar
    exact div_le_div_of_nonneg_right (by norm_num) h1.le
  refine ⟨CX, hCXpos, hCXle, fun t ht ↦ ?_⟩
  have hHX : Layer.PhaseHypRing (R.X t) (T'.pl.P m).M (T'.pl.P m).gammaStar CX
      ((T'.pl.P m).gammaStar * (T'.pl.P m).ell) := by
    have hx := hspec κc g (T'.nbg m ts) R _ _ _ hL43 _ hst t ht _ hℓpos hℓ1
    rw [hCXdef]; exact hx
  exact pdeR_row4_interval_form_s_asm_4_aux_regime g (R.X t) (T'.pl.P m).M (T'.pl.P m).gammaStar CX
      _ hHX hγ1 hCXpos hℓpos hℓle

/-- For `L ≥ 4`, `0 < β ≤ 1/80` and `C ≥ 8 / β + 4`, the power `L ^ C` is at least `exp 30`, `2`,
`10 L`, `L²` and `1`. -/
theorem pdeR_row4_interval_form_s_tr_1_aux_gauge_floor (L C β : ℝ) (hL : 4 ≤ L) (hβ : 0 < β)
    (hβ1 : β ≤ 1 / 80) (hC : 8 / β + 4 ≤ C) :
    Real.exp 30 ≤ L ^ C ∧ 2 ≤ L ^ C ∧ 10 * L ≤ L ^ C ∧ L ^ (2 : ℝ) ≤ L ^ C ∧ 1 ≤ L ^ C := by
  have hC644 : 644 ≤ C := by
    have : 640 ≤ 8 / β := by rw [le_div_iff₀ hβ]; nlinarith
    linarith
  have hL1 : 1 ≤ L := by linarith
  have hmono : ∀ e : ℝ, e ≤ C → L ^ e ≤ L ^ C := fun e he ↦ Real.rpow_le_rpow_of_exponent_le hL1 he
  have h3 : L ^ (3 : ℝ) = L * L * L := by cas
  have hbig : Real.exp 30 ≤ L ^ C := by
    have h4 : (4 : ℝ) ^ (644 : ℝ) ≤ L ^ (644 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hL (by norm_num)
    have he : Real.exp 30 ≤ (4 : ℝ) ^ (644 : ℝ) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
      apply Real.exp_le_exp.mpr
      have hln4 : 1 ≤ Real.log 4 := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1)
            (by have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith)
      nlinarith
    exact he.trans (h4.trans (hmono 644 hC644))
  refine ⟨hbig, ?_, ?_, hmono 2 (by linarith), ?_⟩
  · calc (2 : ℝ) ≤ L * L * L := by nlinarith
      _ = L ^ (3 : ℝ) := h3.symm
      _ ≤ L ^ C := hmono 3 (by linarith)
  · calc 10 * L ≤ L * L * L := by nlinarith
      _ = L ^ (3 : ℝ) := h3.symm
      _ ≤ L ^ C := hmono 3 (by linarith)
  · calc (1 : ℝ) = L ^ (0 : ℝ) := (Real.rpow_zero L).symm
      _ ≤ L ^ C := hmono 0 (by linarith)

/-- Row 4 in interval form: in a row context, with the swirl sizes small against `Gbar0` and a
regular run, layer `m` satisfies the stage PDE row `stagePDE T' Cr m ts`. -/
theorem pdeR_row4_interval_form (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn
    Cε En EnFloor NEn NCd Nrow (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext
    Λnext aPrevNext c t₁ ts m) (hm1 : 1 ≤ m)
    (hH2 : T'.pl.H2m m ts)
    (hH1c : ∃ C : ℝ, 0 < C ∧ 2 * C ≤ (T.pl.P m).gauge (Cr (T.pl.P m).β) ∧ T.pl.H1m m C (T.pl.t m) ∧
      T.pl.H1m m (1.05 * C) (T.pl.t k))
    (hAflat : 1 ≤ T'.pl.Aflat4 m ∧ T'.pl.Aflat4 m ≤ (T'.pl.P m).gauge (Cr (T'.pl.P m).β))
    (hNprev : T'.pl.N (m - 1) ≤ (T'.pl.P m).gauge (Cr (T'.pl.P m).β))
    (hmuS : ∫ t in (T'.nbg m ts).tIn..(T'.nbg m ts).τ, |(T'.nbg m ts).mu t| ≤ 1e-7)
    (hthrκP : 12 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 +
      T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m) / g.r₀ +
        (T'.pl.base.A0 * (2 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1) +
          T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m) +
          ∑ i ∈ Finset.Icc 1 k, |CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ 0| *
            Real.log (T'.pl.P i).N ^ |CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ
              0| * (T'.pl.P i).thetaPark) / b.Gbar0 ≤ 5e-7)
    (hampwin : ∀ u ∈ Icc (T.pl.t k) ts, T'.pl.growth m u * (T'.pl.P m).thetaSeed ≤
      32 * (T'.pl.P m).thetaPark)
    (hreg : T'.RunRegular k t₁) : (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cr m ts := by
  change T'.StagePDEAtRing Cr m ts
  have hmk : m ≤ k := h.hm
  obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k h.run.1.pl
      h.hyps.state.1.t_mono
  have hPm : T'.pl.P m = T.pl.P m := (hsc m hmk).2.2.1
  have hNm : T'.pl.N m = T.pl.N m := (hsc m hmk).2.2.2.1
  have hpsi0 : 0 < T'.pl.psi0 m ∧ T'.pl.psi0 m ≤ 1 / 100 ∧
      (T'.pl.P m).gammaStar ≤ Real.log (T'.pl.N m) ^ (8 / (T'.pl.P m).β + 4) := by
    have h0 := h.hyps.psiGamma m hm1 hmk
    have e : T'.pl.psi0 m = T.pl.psi0 m := by grind
    rw [e, hPm, hNm]; exact h0
  obtain ⟨htimes, hrealW⟩ := pdeR_row4_interval_form_s_asm_2_aux_witness (h := h) (hm1 := hm1)
  obtain ⟨R, hkin, _, _, _, _, _, _⟩ := hrealW
  obtain ⟨hwf, hcoef, hexact, hgrowth, himu⟩ := pdeR_row4_interval_form_s_asm_2_aux_K8 (h := h)
      (hm1 := hm1) (hreg := hreg) (R := R) (hkin := hkin)
  have hgeo := pdeR_row4_interval_form_s_cyl_6_aux_hgeo (h := h) (hm1 := hm1)
  have hera : ts - T'.pl.tIn m ≤ 2 * Real.log (T'.pl.N m) :=
    pdeR_row4_interval_form_s_cyl_6_aux_eraAt (h := h) (n := m) (hn1 := hm1)
      (hnk := hmk.trans (Nat.le_succ k))
  have htera := pdeR_row4_interval_form_s_cyl_6_aux_tera_le_gauge (h := h) (hm1 := hm1)
  have hante := pdeR_row4_interval_form_s_cyl_6_aux_rowAnteSelf (h := h) (hm1 := hm1)
  have hH2R := pdeR_row4_interval_form_s_asm_2_aux_K3 (h := h) (hm1 := hm1) (hH2 := hH2)
      (R := R) (hkin := hkin)
  have hD0 : Layer.DressHyp R 1.2e-6 :=
    pdeR_row4_interval_form_s_asm_2_aux_dress (h := h) (hm1 := hm1) (R := R) (hkin := hkin)
      (hmuS := hmuS) (hthrκP := hthrκP) (hreg := hreg)
  obtain ⟨C, hC, hCr, hown, hcert⟩ := hH1c
  have hH1 := pdeR_row4_interval_form_s_asm_2_aux_K6 (h := h) (hm1 := hm1) (R := R) (hkin := hkin)
      (ε := 1.2e-6) (hD := hD0)
    (C := C) (hC := hC) (hCr := hCr) (hown := hown) (hcert := hcert)
  obtain ⟨Ct, hCgR, hCt⟩ := h.hyps.rows.2.2.1
  obtain ⟨CX, hCX0, hCXg, hph⟩ : ∃ CX : ℝ, 0 < CX ∧ CX ≤ (T'.pl.P m).gauge (Cr (T'.pl.P m).β) ∧
      ∀ t ∈ Icc (T'.pl.tIn m) ts,
        Layer.PhaseRegimeRing g (R.X t) (T'.pl.P m).M (T'.pl.P m).gammaStar CX
        ((T'.pl.P m).gammaStar * (T'.pl.P m).ell) :=
    pdeR_row4_interval_form_s_asm_4_aux_K2 (h := h) (hm1 := hm1) (hpsi0 := hpsi0) (R := R)
      (hwf := hwf) (hgeo := hgeo)
      (hera := hera) (hH2R := hH2R) (hante := hante) (Ct := Ct) (hCt := hCt) (hCgR := hCgR)
  have hβ0 : 0 < (T'.pl.P m).β := (T'.pl.P m).β_pos
  have hβ1 : (T'.pl.P m).β ≤ 1 / 80 := (T'.pl.P m).β_le
  have hCrge : 8 / (T'.pl.P m).β + 4 ≤ Cr (T'.pl.P m).β := h.hyps.cg _ hβ0 hβ1
  have hCr0 : 0 ≤ Cr (T'.pl.P m).β := by
    have : 0 < 8 / (T'.pl.P m).β := by positivity
    linarith
  have hlogN : 4 ≤ Real.log (T'.pl.N m) := h.logN4 m hm1 (hmk.trans (Nat.le_succ k))
  have hNmP : T'.pl.N m = (T'.pl.P m).N := by
    unfold Tower.TowerData.N; rw [ite_eq_right (by omega : m ≠ 0)]
  have hlogN' : 4 ≤ Real.log (T'.pl.P m).N := by rw [← hNmP]; exact hlogN
  have hNpos' : 0 < (T'.pl.P m).N := Real.exp_pos _
  have hgk : (T'.pl.P m).gauge (Cr (T'.pl.P m).β) = Real.log (T'.pl.N m) ^ Cr (T'.pl.P m).β := by
    rw [hNmP]; rfl
  have hGF := pdeR_row4_interval_form_s_tr_1_aux_gauge_floor (Real.log (T'.pl.N m))
      (Cr (T'.pl.P m).β) (T'.pl.P m).β
    hlogN hβ0 hβ1 hCrge
  have htIn_le : T'.pl.tIn m ≤ ts := htimes.2.1.le.trans htimes.2.2.1
  have htIn_t1 : T'.pl.tIn m ≤ t₁ := htIn_le.trans htimes.2.2.2.1
  obtain ⟨Kc', hKcCR, hKcP, hKcT, hKcX⟩ : ∃ Kc' : S4Const, Kc'.CR' = 1.1 * C * Real.exp 2e-7 ∧
      Kc'.P = Real.log (T'.pl.N m) ^ Cr (T'.pl.P m).β ∧
      Kc'.Tera = 2 * Real.log (T'.pl.N m) ∧ Kc'.CX = CX :=
    ⟨{ CR' := 1.1 * C * Real.exp 2e-7, P := Real.log (T'.pl.N m) ^ Cr (T'.pl.P m).β,
        Tera := 2 * Real.log (T'.pl.N m), CX := CX,
       CR'_pos := by positivity, P_one := Real.one_le_rpow (by linarith) hCr0, Tera_pos := by
         linarith, CX_pos := hCX0 },
      rfl, rfl, rfl, rfl⟩
  obtain ⟨hH4, hGl, hr0, hmu⟩ := pdeR_row4_interval_form_s_cyl_6_aux_rows (h := h) (hm1 := hm1)
      (Kc' := Kc') (hKcP := hKcP)
  have hH6 : ts - T'.pl.tIn m ≤ Kc'.Tera := by rw [hKcT]; exact hera
  have hH1' : ∀ s' ∈ Icc (T'.pl.tIn m) ts, ∀ u ∈ Icc (T'.pl.tIn m) ts, s' ≤ u →
      ‖R.Rhat u s'‖ * R.growth s' ≤ Kc'.CR' * R.growth u := fun s' hs' u hu hsu ↦ by
        rw [hKcCR]; exact hH1 s' hs' u hu hsu
  have hph' : ∀ t ∈ Icc (T'.pl.tIn m) ts,
      Layer.PhaseRegimeRing g (R.X t) (T'.pl.P m).M (T'.pl.P m).gammaStar Kc'.CX
      ((T'.pl.P m).gammaStar * (T'.pl.P m).ell) := fun t ht ↦ by rw [hKcX]; exact hph t ht
  have hNK : T'.NodeKinematics k t₁ := h.run.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAeq : (T'.nbg m ts).Aflat = T'.pl.Aflat4 m := by
    have hflat := h.core (T'.pl.tIn m) ⟨htimes.1, htIn_le⟩
    refine (K0e_nbg_Aflat T' m ts htIn_le hflat.fderiv hflat.differentiableAt (fun i hi ↦ ?_)
      (hNK.insert m hm1 (by omega) htIn_t1)).1
    have hjt := hreg.thL i (by omega)
    have hmem : (T'.pl.tIn m, (0 : R2)) ∈ Icc (T'.pl.tIn i) t₁ ×ˢ (univ : Set R2) :=
      ⟨⟨hreg.tIn_mono i m (by omega) (by omega), htIn_t1⟩, mem_univ _⟩
    have hslice : ContDiffWithinAt ℝ ∞ (fun x : R2 ↦ T'.pl.θL i (T'.pl.tIn m) x) univ 0 :=
      (hjt (T'.pl.tIn m, 0) hmem).comp 0 ((contDiffWithinAt_const.prodMk contDiffWithinAt_id))
        (fun x _ ↦ ⟨hmem.1, mem_univ _⟩)
    exact (hslice.differentiableWithinAt (by simp)).differentiableAt Filter.univ_mem
  have hN1 : 1 ≤ T'.pl.N (m - 1) := by
    have hpos : 0 < T'.pl.N (m - 1) := (h.burnin hm1).1
    rcases Nat.lt_or_ge m 2 with hm2 | hm2
    · have hm0 : m - 1 = 0 := by omega
      have hN0 : T'.pl.N 0 = T'.pl.base.N0 := by unfold Tower.TowerData.N; simp
      rw [hm0, hN0]
      have h1 := h.baseRun.N0_ge
      rw [h.baseRun.normalisation] at h1
      have h2 : (2 : ℝ) ≤ Real.sqrt 1e5 := (Real.le_sqrt' (by norm_num)).2 (by norm_num)
      linarith
    · exact (Real.log_nonneg_iff hpos).1 (by linarith [h.logN4 (m - 1) (by omega) (by omega)])
  have he2 : Real.exp 2e-7 ≤ 20 / 11 := by cega
  have hg30 : Real.exp 30 ≤ (T'.pl.P m).gauge (Cr (T'.pl.P m).β) := by rw [hgk]; exact hGF.1
  have hgaugeH : Layer.GaugeHyp κc (T'.pl.P m) (T'.nbg m ts).toBackground Kc' (T'.pl.N (m - 1))
      (Cr (T'.pl.P m).β) :=
    { N_ge := (Real.le_log_iff_exp_le hNpos').1 (by linarith)
      psi0_le := by
        have h := hpsi0.2.1
        change (T'.pl.P m).psi0 ≤ 0.01
        have : T'.pl.psi0 m = (T'.pl.P m).psi0 := rfl
        rw [← this]; linarith
      CR' := by
        rw [hKcCR, hPm]
        have h1 : 1.1 * C * Real.exp 2e-7 ≤ 1.1 * C * (20 / 11) :=
          mul_le_mul_of_nonneg_left he2 (by positivity)
        linarith
      P := le_of_eq (by rw [hKcP, hgk])
      Tera := by rw [hKcT]; exact htera
      CX := by rw [hKcX]; exact hCXg
      gammaStar := by
        rw [hgk]
        exact hpsi0.2.2.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hCrge)
      psi0_pos := hpsi0.1
      Aflat := by grind
      kappa := by
        have hκlog := h.hyps.klog
        have hκpos := h.hyps.kpos
        have hκ1 : κc ≤ Real.exp 30 := by
          have h := (abs_le.1 hκlog).2
          calc κc = Real.exp (Real.log κc) := (Real.exp_log hκpos).symm
            _ ≤ Real.exp 30 := Real.exp_le_exp.2 h
        have hκ2 : Real.exp (-30) ≤ κc := by
          have h := (abs_le.1 hκlog).1
          calc Real.exp (-30) ≤ Real.exp (Real.log κc) := Real.exp_le_exp.2 h
            _ = κc := Real.exp_log hκpos
        refine ⟨hκpos, hκ1.trans hg30, ?_⟩
        have hinv : ((T'.pl.P m).gauge (Cr (T'.pl.P m).β))⁻¹ ≤ (Real.exp 30)⁻¹ :=
          inv_anti₀ (Real.exp_pos 30) hg30
        rw [← Real.exp_neg] at hinv
        exact hinv.trans hκ2
      Nprev := ⟨hN1, hNprev⟩ }
  obtain ⟨Kc', hRH, hGl⟩ : ∃ Kc' : S4Const,
      Layer.RecipeHyp (T'.pl.P m) R Kc' (T'.pl.N (m - 1)) (Cr (T'.pl.P m).β) ∧
      Layer.S4GlobalHypRing (T'.nbg m ts) (T'.pl.P m) Kc' :=
    ⟨Kc', recipeHyp_on_era T' m ts R Kc' (Cr (T'.pl.P m).β) hwf hph' hH2R hgeo hH4 hH1' hH6 hcoef
      hexact hgrowth himu
      hgaugeH hr0 hmu, hGl⟩
  have hAmp : Layer.AmpBound (T'.pl.P m) R :=
    pdeR_row4_interval_form_s_asm_2_aux_ampBound (h := h) (hm1 := hm1) (R := R) (hkin := hkin)
      (hampwin := hampwin)
  have hD : Layer.DressHyp R 1.2e-6 :=
    pdeR_row4_interval_form_s_asm_2_aux_dress (h := h) (hm1 := hm1) (R := R) (hkin := hkin)
      (hmuS := hmuS) (hthrκP := hthrκP) (hreg := hreg)
  exact ⟨R, hkin, hAmp, Kc', hRH, hGl, 1.2e-6, by norm_num, hD⟩

/-- The base node row: up to `ts ≤ 2 log N 1` the base layer satisfies `Lnode0` with the excursion
letter of `En`. -/
theorem pdeR_rowBase0
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts k)
    (hNR : NodeRowsBound g κc Pr K hK χ₀ hχ η b Cr Cd En EnFloor NEn NCd Nrow)
    (hψ1 : ∀ v ∈ Icc 0 ts, |deriv T'.pl.ψ v| ≤ 1)
    (hexc : ∀ u ∈ Icc 0 ts, T'.dTot 0 u ≤
      T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (excLetter En) 1)
    (hnode1 : T'.Lnode En 1 (T'.pl.tIn 1) ts)
    (hts2 : ts ≤ 2 * Real.log (T'.pl.N 1)) :
    T'.Lnode0 (excLetter En) 0 ts := by
  obtain ⟨hη, ρ, hρ, hf1, hrows, hκ', hCr', hFloor, hThr, hCd13, _, -⟩ := hNR
  have hk1 : 1 ≤ k := h.hyps.hk
  have hEn : ∀ β', 0 < β' → β' ≤ 1 / 80 →
      nodeRowsFloor g κc Pr K hK χ₀ hχ η b Cr Cd (rowShareExp Cr) Nrow hrows β' ≤ En β' := by
    intro β' h0 h80; rw [← hFloor]; exact h.enFloor β' h0 h80
  have hspec := nodeRows0_spec g κc Pr K hK χ₀ hχ η hη b ρ hρ hf1 Cr Cd (rowShareExp Cr) Nrow
      hrows En hEn T'
    (excLetter En) k ts
  have hrun := h.run
  have hag : T.AgreesUpTo T' k := hrun.1
  have hP1 : T'.pl.P 1 = T.pl.P 1 := (hag.pl.params 1 hk1).1
  have hbase : T'.pl.base = T.pl.base := hag.pl.base
  have hSR := h.hyps.state.1
  have ht0k : 0 ≤ T.pl.t k := by
    rw [← hSR.t_zero]
    exact hSR.t_mono.monotoneOn (by simp) (by simp) (Nat.zero_le k)
  have hts0 : 0 ≤ ts := ht0k.trans h.ts_mem.1
  have htst1 : ts ≤ t₁ := h.ts_mem.2
  have hthr1 : nodeRowsThr g κc Pr K hK χ₀ hχ η hη b ρ hρ hf1 Cr Cd (rowShareExp Cr) Nrow hrows
      En (T'.betaL 1) ≤
      T'.pl.N 1 := by
    change nodeRowsThr g κc Pr K hK χ₀ hχ η hη b ρ hρ hf1 Cr Cd (rowShareExp Cr) Nrow hrows En
        (T'.pl.P 1).β ≤ _
    rw [← hThr]; exact h.thrEn 1 le_rfl (by omega)
  have hN1eq : T'.pl.N 1 = T.pl.N 1 := by simp [Tower.TowerData.N, hP1]
  have hN1pos : 0 < T.pl.N 1 := by
    simp only [Tower.TowerData.N, one_ne_zero, ↓reduceIte]; exact Real.exp_pos _
  have hN1pos' : 0 < T'.pl.N 1 := by rw [hN1eq]; exact hN1pos
  have hL4 : 4 ≤ Real.log (T'.pl.N 1) := h.logN4 1 le_rfl (by omega)
  have hL1 : 1 ≤ Real.log (T'.pl.N 1) := by linarith
  obtain ⟨-, hAbs1, -⟩ := h.hyps.absRing 1 le_rfl hk1
  have hG1 : T'.gaugeL Cn 1 ≤ T'.pl.N 1 ^ ((T'.pl.P 1).β / 4) := by
    rw [pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T' Cn 1 one_ne_zero, hN1eq, hP1]
    exact pdeR_row4_interval_form_s_cyl_6_aux_SL hN1pos hAbs1
  have hGCn0 : 0 ≤ T'.gaugeL Cn 1 := by
    rw [pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T' Cn 1 one_ne_zero]
    exact Real.rpow_nonneg (by linarith) _
  have hGX : T'.gaugeL (excLetter En) 1 ≤ T'.pl.N 1 ^ ((T'.pl.P 1).β / 4) :=
    (h.halfExc.trans (half_le_self hGCn0)).trans hG1
  have hBX : T'.BaseOKRing (excLetter En) b := { h.baseRun with }
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsmooth, hdiff, -, -, hst₁, -, hNK₁, -⟩ := h.run
  have hsteer₁ : T'.SteerAlongRun η t₁ := hst₁
  have hsteer : T'.SteerAlongRun η ts :=
    ⟨hsteer₁.1, fun u hu ↦ hsteer₁.2 u ⟨hu.1, hu.2.trans htst1⟩⟩
  have hNK : T'.NodeKinematics k ts :=
    pdeR_row4_interval_form_s_cyl_6_aux_kin_restrict T' k hNK₁ htst1 hts0
  have hψ : ∀ u ∈ Icc 0 ts, HasDerivWithinAt T'.pl.ψ (deriv T'.pl.ψ u) (Icc 0 ts) u ∧
      |deriv T'.pl.ψ u| ≤ 1 := by
    intro u hu
    refine ⟨?_, hψ1 u hu⟩
    rcases eq_or_lt_of_le hu.1 with h0 | h0
    · subst h0
      have hσ : Real.sqrt (κc * T'.pl.base.A0) = Real.sqrt 1e5 := by rw [h.baseRun.normalisation]
      have hw : 0 < T'.pl.base.firstFreeLength / Real.sqrt (κc * T'.pl.base.A0) := by
        rw [hσ]; exact div_pos T'.pl.base.firstFreeLength_pos (Real.sqrt_pos.mpr (by norm_num))
      set w := T'.pl.base.firstFreeLength / Real.sqrt (κc * T'.pl.base.A0)
      have hzero : ∀ t' ∈ Icc 0 w, T'.pl.ψ t' = 0 := h.baseRun.free_window
      have hright : HasDerivWithinAt T'.pl.ψ 0 (Icc 0 ts) 0 := by
        have hc : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Icc 0 ts) 0 :=
          hasDerivWithinAt_const _ _ _
        refine hc.congr_of_eventuallyEq ?_ (by simpa using hzero 0 ⟨le_rfl, hw.le⟩)
        have hmem : Icc 0 w ∈ 𝓝[Icc 0 ts] (0 : ℝ) :=
          nhdsWithin_mono (0 : ℝ) (fun _ ↦ And.left) (Icc_mem_nhdsGE hw)
        filter_upwards [hmem] with t ht using hzero t ht
      have hd0 : deriv T'.pl.ψ 0 = 0 := by
        by_cases hdiff0 : DifferentiableAt ℝ T'.pl.ψ 0
        · have h2 : HasDerivWithinAt T'.pl.ψ (deriv T'.pl.ψ 0) (Icc 0 ts)
              0 := hdiff0.hasDerivAt.hasDerivWithinAt
          rcases eq_or_lt_of_le hts0 with _ | hts
          · have hrightw : HasDerivWithinAt T'.pl.ψ 0 (Icc 0 w) 0 := by
              have hc : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Icc 0 w) 0 :=
                hasDerivWithinAt_const _ _ _
              exact hc.congr (fun t ht ↦ hzero t ht) (hzero 0 ⟨le_rfl, hw.le⟩)
            exact (uniqueDiffOn_Icc hw 0 ⟨le_rfl, hw.le⟩).eq_deriv _
                hdiff0.hasDerivAt.hasDerivWithinAt hrightw
          · exact (uniqueDiffOn_Icc hts 0 ⟨le_rfl, hts.le⟩).eq_deriv _ h2 hright
        · exact deriv_zero_of_not_differentiableAt hdiff0
      rw [hd0]; exact hright
    · rcases eq_or_lt_of_le (hu.2.trans htst1) with h1 | h1
      · have hd : DifferentiableAt ℝ T'.pl.ψ u := by rw [h1]; exact hdiff.2.1
        exact hd.hasDerivAt.hasDerivWithinAt
      · have hd : DifferentiableAt ℝ T'.pl.ψ u :=
          ((hsmooth.differentiableOn (by simp)) u ⟨hu.1, hu.2.trans htst1⟩).differentiableAt
            (Icc_mem_nhds h0 h1)
        exact hd.hasDerivAt.hasDerivWithinAt
  have hOm : ∀ u ∈ Icc 0 ts, |T'.pl.Om0 u| ≤ 3.3 * Real.sqrt (κc * T'.pl.base.A0) :=
    pdeR_row4_interval_form_s_cyl_6_aux_Om0all (h := h)
  have hint : IntervalIntegrable (fun u ↦ ‖T'.xcDot u‖) MeasureTheory.volume 0 ts :=
    hNK.centre_cont.norm.intervalIntegrable_of_Icc hts0
  have hN0sq : T'.pl.base.N0 ^ 2 ≤ T'.pl.N 1 := by
    have hb := h.hyps.basesmall.1
    rw [← hbase, ← hN1eq] at hb
    have hN0 : 0 ≤ T'.pl.base.N0 := T'.pl.base.N0_pos.le
    set L := Real.log (T'.pl.N 1) with hL
    have hLe : L ≤ Real.exp (L / 2) := by
      have h1 : L / 2 - 1 + 1 ≤ Real.exp (L / 2 - 1) := Real.add_one_le_exp _
      have h2 : Real.exp (L / 2 - 1) = Real.exp (L / 2) * Real.exp (-1) := by
        rw [← Real.exp_add]; ring_nf
      have h3 : Real.exp (-1) ≤ 1 / 2 := by cega
      have h4 : 0 ≤ Real.exp (L / 2) := (Real.exp_pos _).le
      nlinarith
    have hsq : Real.exp (L / 2) ^ 2 = T'.pl.N 1 := by
      rw [← Real.exp_nat_mul]; push_cast
      rw [show (2 : ℝ) * (L / 2) = L by ring, hL, Real.exp_log hN1pos']
    have hL0 : 0 ≤ L := by linarith
    calc T'.pl.base.N0 ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hN0 hb 2
      _ ≤ Real.exp (L / 2) ^ 2 := pow_le_pow_left₀ hL0 hLe 2
      _ = T'.pl.N 1 := hsq
  have hβ1 : (T'.pl.P 1).β = 1 / 80 := hBX.beta1
  have hEnpos : 0 ≤ En (1 / 80) := by
    have hc := h.hyps.cg (1 / 80) (by norm_num) (by norm_num)
    have hd := h.hyps.cd (1 / 80) (by norm_num) (by norm_num)
    linarith [hd.1, hd.2]
  have hGE' : T'.gaugeL En 1 = Real.log (T'.pl.N 1) ^ En (1 / 80) := by
    rw [pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T' En 1 one_ne_zero, hβ1]
  have hGX' : T'.gaugeL (excLetter En) 1 = Real.log (T'.pl.N 1) ^ (2 * En (1 / 80) + 40) := by
    rw [pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T' (excLetter En) 1 one_ne_zero, hβ1]; rfl
  have hGE : T'.gaugeL En 1 ≤ T'.gaugeL (excLetter En) 1 := by
    rw [hGE', hGX']
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hL2 : Real.log (T'.pl.N 1) ^ 2 ≤ T'.gaugeL (excLetter En) 1 := by
    rw [hGX', ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by push_cast; linarith)
  exact hspec hts0 hthr1 hts2 (fun β ↦ le_rfl) hGX hBX hsteer hNK hψ hOm hint hN0sq hexc hGE hL2
    (fun u hu ↦ hnode1.dist u hu)

end Rows

section Chain
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
  (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts)
  (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)

/-- The row antecedents of the child along the run: under the stage hypotheses, the carried
conditions on `[t k, t₁]`, the size conditions on the new frequency and `log N j ≥ 4`, the child
satisfies `RowAnteRing` at `t₁`. -/
theorem rowAnteRing_child_along_run
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hB' : T'.BaseOKRing Cn b)
    (hcar : ∀ s ∈ Icc (T.pl.t k) t₁, StageCarried Cn T T' k s)
    (hpre : ∀ s ∈ Icc (T.pl.t k) t₁,
      StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k s ∧
      StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k s)
    (hlam : NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
      Real.log ((T'.pl.P (k + 1)).N) ∧
      T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
      Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
      T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β) ∧
      5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N))
    (hlogN4 : ∀ j, 1 ≤ j → j ≤ k + 1 → 4 ≤ Real.log (T'.pl.N j)) :
    T'.RowAnteRing K hK χ₀ hχ (fun T τ ↦ T.SteerAlongRun η τ) Cr Cn Nrow b k (k + 1) t₁ := by
  have hkt₁ : T.pl.t k ≤ t₁ := hrun.2.2.2.1
  have hpre₁ := hpre t₁ ⟨hkt₁, le_rfl⟩
  exact rowAnteRing_child_along_run_s_cyl_6_aux_rowAnteAt K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc
      b T k βnext Λnext aPrevNext
    ⟨hD, hrun, hB', ⟨hkt₁, le_rfl⟩, hcar, hlam, hlogN4⟩ (k + 1) (by omega) le_rfl
    (fun j hj hjk ↦ hpre₁.2 j hj (by omega)) (fun j hj hjk ↦ (hpre₁.1 j hj (by omega)).1)

end Chain
end Tower
end EulerBlowup.Ring
