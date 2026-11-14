/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Basic
import BoussinesqBlowup.Original.Evolution.MemberRuns.HistoryFields
import BoussinesqBlowup.Original.StageStep.TheoremH.ChainStep.ClosedHalf
import BoussinesqBlowup.Original.TowerEstimates.TheoremR.Rates
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.Original.SolutionConstruction.TimeRegularity.FanBounds
import CAS.CEGA

/-!
# The fan identities and the fan kit

The identities of the fan on a stage (`fan_ident`): the wave vectors up to `k + 1` are nonzero
and their tilts and unit vectors are related. `fan_frame` writes the frame of a layer through its
tilt. `fan_kit` turns the fan bounds of order `a` into weighted bounds on the time derivatives of
the tilts, the shears and the site gradients, through weighted bounds for `sin`, `cos`,
derivatives and linear equations `q' = h q`, and `fan_kit_of_rows` gives the kit of a planar tower
from its fan rows.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace SolutionConstruction

open Layer Tower

variable {κ : ℝ} {Pr : Profiles}

open Reg

/-- A nonzero vector with tilt below `π` lies in the slit plane after rotation by `conj i`. -/
theorem fan_ident_aux_slit (v : R2) (hv : v ≠ 0)
    (hτ : Complex.arg ((⟨v 0, v 1⟩ : ℂ) * (starRingEnd ℂ) Complex.I) < Real.pi) :
    (⟨v 0, v 1⟩ : ℂ) * (starRingEnd ℂ) Complex.I ∈ Complex.slitPlane := by
  obtain ⟨-, -, hn⟩ := Tower.lever_tilt_eq_excursion_aux_geom v
  rw [Complex.mem_slitPlane_iff_arg]
  refine ⟨hτ.ne, fun h0 ↦ hv ?_⟩
  have : ‖v‖ = 0 := by rw [← hn, h0, norm_zero]
  exact norm_eq_zero.1 this

/-- The identities of the fan on stage `k`: every wave vector up to `k + 1` is nonzero, the tilts
and the site gradients satisfy the transport identities, and `Strue k` is the rotation rate of the
parent's unit wave vector under the background gradient without the stirrer. -/
theorem fan_ident (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T)
    (k : ℕ) (hk : 1 ≤ k) :
    ∀ u ∈ Ioo (T.t k) (T.t (k + 1)), u < T.Tstar →
      (∀ l, 1 ≤ l → l ≤ k + 1 → T.xiN l u ≠ 0 ∧
        HasDerivAt (T.xiN l) (-(ContinuousLinearMap.adjoint (T.Dlt l u) (T.xiN l u))) u) ∧
      (∀ l, 1 ≤ l → l ≤ k → HasDerivAt (T.Omega l) (κ * T.Agrad l u * Real.sin (T.tauTilt l u)) u) ∧
      (∀ l, 1 ≤ l → l ≤ k →
        HasDerivAt (T.tauTilt l) (-inner ℝ (unitVec (T.xiN l u))
          ((T.Dlt l u) (perp (unitVec (T.xiN l u))))) u) ∧
      (∀ l, 1 ≤ l → l ≤ k → HasDerivAt (fun x ↦ Real.log (T.Agrad l x))
        (T.aGen l u * T.Aflat4 l * T.Omega l u / (T.N l * T.Theta l u)
          - inner ℝ (unitVec (T.xiN l u)) ((T.Dlt l u) (unitVec (T.xiN l u)))) u) ∧
      (∀ l, l ≤ k + 1 → ∀ v w : R2, inner ℝ v ((T.Dlt l u) w) =
        deriv T.ψ u * inner ℝ v (Jop w) + ∑ l' ∈ Finset.range l, inner ℝ v ((Reg.siteD T l' u) w)) ∧
      T.Strue k u = -inner ℝ (unitVec (T.xiN k u))
        ((T.Dlt k u - deriv T.ψ u • (Jop : R2 →L[ℝ] R2)) (perp (unitVec (T.xiN k u)))) := by
  intro u hu huT
  have hκ := hT.klog.1
  have hk1 : 1 ≤ k + 1 := by omega
  have hSF := staircase_facts NStar Cg T hT
  have hmonoT := hSF.t_strictMono.monotone
  have hI : u ∈ T.I k := ⟨hu.1.le, hu.2.le⟩
  have hIk1 : T.t (k + 1) ∈ T.I (k + 1) := ⟨le_rfl, hmonoT (by omega)⟩
  have ht_le : ∀ i, i ≤ k → T.t i ≤ u := fun i hi ↦ (hmonoT hi).trans hu.1.le
  have htIn_lt : ∀ l, l ≤ k + 1 → T.tIn l < u := fun l hl ↦ by
    change T.t (l - 1) < u; exact (hmonoT (show l - 1 ≤ k by omega)).trans_lt hu.1
  obtain ⟨Cε, -, hjets⟩ := hT.jets
  have hred : T.StateRed k := (hT.state k hk).1
  have hsplit : ∀ l, l ≤ k + 1 → ∀ v w : R2, inner ℝ v ((T.Dlt l u) w) =
      deriv T.ψ u * inner ℝ v (Jop w) + ∑ l' ∈ Finset.range l,
        inner ℝ v ((Reg.siteD T l' u) w) := by
    intro l hl v w
    have hev : T.uSt u =ᶠ[nhds 0] ⇑((deriv T.ψ u) • Jop) := by
      filter_upwards [Metric.ball_mem_nhds (0 : R2) (by norm_num : (0 : ℝ) < 2)] with y hy
      rw [smul_apply, Tower.TowerData.uSt,
        TowerEstimates.TowerData.steering_site_gradient_aux2 Pr.H Pr.hH y (by simpa using hy)]
    have hdSt : DifferentiableAt ℝ (T.uSt u) 0 :=
      ((deriv T.ψ u) • Jop).differentiableAt.congr_of_eventuallyEq hev
    have hfSt : fderiv ℝ (T.uSt u) 0 = (deriv T.ψ u) • Jop :=
      TowerEstimates.TowerData.steering_site_gradient T u
    have hdu : ∀ i' ∈ Finset.range l, DifferentiableAt ℝ (T.uL i' u) 0 := fun i' hi' ↦
      (hjets i' u (ht_le i' (by have := Finset.mem_range.1 hi'; omega)) huT).diffu
    have hU : (T.bg l u).U u = fun x ↦ T.uSt u x + ∑ i' ∈ Finset.range l, T.uL i' u x := by
      funext x; simp [Tower.TowerData.bg, Tower.TowerData.Ult]
    have hD : T.Dlt l u = fderiv ℝ (T.uSt u) 0 + ∑ i' ∈ Finset.range l, fderiv ℝ (T.uL i' u) 0 := by
      rw [Tower.TowerData.Dlt, Background.D, hU,
          fderiv_fun_add hdSt (DifferentiableAt.fun_sum hdu), fderiv_fun_sum hdu]
    rw [hD, hfSt]
    simp only [add_apply, smul_apply, sum_apply, inner_add_right,
      inner_smul_right, inner_sum]
    rfl
  have hpk : ∀ l, 1 ≤ l → l ≤ k + 1 → ∃ R : RecipeKin κ (T.P l).M (T.bg l (T.t (k + 1))),
      T.IsKinOn l (T.t (k + 1)) R ∧ Layer.AmpBound (T.P l) R ∧ (T.bg l (T.t (k + 1))).WellFormed ∧
      0 < T.Aflat4 l := by
    intro l hl1 hl
    obtain ⟨-, -, ⟨R, hKin, hAmp, K, hS4, hG, -⟩, -⟩ :=
      hT.older (k + 1) hk1 (T.t (k + 1)) hIk1 l hl1 hl
    refine ⟨R, hKin, hAmp, hS4.wf, ?_⟩
    have hAf : (T.bg l (T.t (k + 1))).Aflat = T.Aflat4 l := by
      simp only [Tower.TowerData.Aflat4, Tower.TowerData.Glt, Background.Aflat, Background.G,
          Tower.TowerData.bg,
        min_self, min_eq_left ((htIn_lt l hl).le.trans hu.2.le)]
    rw [← hAf]; linarith [hG.Aflat.1]
  have hTT : ∀ l, 1 ≤ l → l ≤ k + 1 → T.xiN l u ≠ 0 ∧
      HasDerivAt (T.xiN l) (-(ContinuousLinearMap.adjoint (T.Dlt l u) (T.xiN l u))) u := by
    intro l hl1 hl
    obtain ⟨R, hKin, -, hwf, -⟩ := hpk l hl1 hl
    obtain ⟨htr, -, hne⟩ := TowerEstimates.TowerData.xiN_transport T l hl1 (T.t (k + 1)) R hKin hwf
    have huI : u ∈ Icc (T.tIn l) (T.t (k + 1)) := ⟨(htIn_lt l hl).le, hu.2.le⟩
    exact ⟨hne u huI, (htr u huI).hasDerivAt (Icc_mem_nhds (htIn_lt l hl) hu.2)⟩
  have hψsmall : ∀ m, 1 ≤ m → m ≤ k + 1 → 0 < T.psi0 m ∧ T.psi0 m ≤ 0.0069 := fun m hm1 hm ↦
    ⟨((TowerEstimates.TowerData.schedule_sizes T (k + 1) Cg
      (hT.state (k + 1) hk1)).1 m hm1 hm).1,
     ((TowerEstimates.TowerData.schedule_sizes T (k + 1) Cg
       (hT.state (k + 1) hk1)).1 m hm1 hm).2.1⟩
  have hτk : |T.tauTilt k u| < Real.pi / 2 := by
    obtain ⟨hc, hrunK⟩ := hT.run k hk
    have ht0 : 0 ≤ T.t k := by rw [← hSF.t_zero]; exact hmonoT (Nat.zero_le _)
    have hprun := Tower.isPartialRun_of_isStageRun T T k ⟨T.Dsel k, hc.1, hc.2⟩ _ hrunK
        ht0 (T.t (k + 1))
      ⟨hmonoT (by omega), le_rfl⟩
    obtain ⟨-, -, -, hwfk, -⟩ := hpk k hk (by omega)
    have hms : T.manStart (k + 1) ≤ T.t (k + 1) := hrunK.tD_gt.2.le
    have hψ := hψsmall (k + 1) (by omega) le_rfl
    obtain ⟨ψref, h1, h2, h3⟩ :=
      Tower.lever_tilt_eq_excursion_aux_hpe T T k _ _ (T.t (k + 1)) hprun hms hψ.1
      (by linarith [Real.pi_gt_three, hψ.2])
    obtain ⟨hwin, -, -, hman⟩ :=
      Tower.lever_tilt_eq_excursion T T k hk _ _ (T.t (k + 1)) hprun Cg (hT.state k hk)
      hwfk ⟨ψref, h1, h2, h3⟩
    rcases le_or_gt u (T.manStart (k + 1)) with hum | hum
    · rw [hwin u ⟨hu.1.le, le_min hu.2.le hum⟩, abs_zero]; positivity
    · have huM : u ∈ Icc (T.manStart (k + 1)) (T.t (k + 1)) := ⟨hum.le, hu.2.le⟩
      rw [hman hms ψref h1 h2 u huM]; exact h3 u huM
  have hτlt : ∀ l, 1 ≤ l → l ≤ k → T.tauTilt l u < Real.pi := by
    intro l hl1 hl
    rcases lt_or_eq_of_le hl with hlt | heq
    · have hab := (hT.older k hk u hI l hl1 hl).2.1 (by omega)
      have h := (hab.tilt u ⟨ht_le (l + 1) (by omega), le_rfl⟩).2
      have hψ := (hψsmall (l + 1) (by omega) (by omega)).2
      nlinarith [Real.pi_gt_three, (hψsmall (l + 1) (by omega) (by omega)).1]
    · rw [heq]; linarith [(abs_lt.1 hτk).2, Real.pi_pos]
  have hR1 : ∀ l, 1 ≤ l → l ≤ k →
      HasDerivAt (T.Omega l) (κ * T.Agrad l u * Real.sin (T.tauTilt l u)) u := by
    intro l hl1 hl
    obtain ⟨R, hKin, hAmp, hwf, hA4⟩ := hpk l hl1 (by omega)
    have hramp : T.tIn l + (T.N (l - 1))⁻¹ ≤ T.t l := hred.ramp_end l hl1 hl
    have htlu : T.t l < u := (hmonoT hl).trans_lt hu.1
    have hu' : u ∈ Ioo (T.tIn l + (T.N (l - 1))⁻¹) (T.t (k + 1)) := ⟨by linarith, hu.2⟩
    obtain ⟨-, -, -, -, hode⟩ := TowerEstimates.TowerData.amp_ode T l hl1 hκ hA4 _ R hKin hwf
    have hΩ := (hode u hu').2
    have hN : 0 < T.N (l - 1) := TowerEstimates.TowerData.amp_ode_aux_N_pos T (l - 1)
    have hw1 : T.ramp l u = 1 :=
      (Layer.ramp_flat Pr (T.bg l (T.t (k + 1))) (T.N (l - 1)) hN u).2
        (show T.tIn l + (T.N (l - 1))⁻¹ ≤ u by linarith)
    have huera : u ∈ Icc (T.tIn l) (T.t (k + 1)) := ⟨(htIn_lt l (by omega)).le, hu.2.le⟩
    have htin : T.tIn l ∈ Icc (T.tIn l) (T.t (k + 1)) := ⟨le_rfl, huera.1.trans huera.2⟩
    have hg0 : 0 ≤ T.growth l u := by
      have h := (hAmp u huera).1
      have heq : R.growth u = T.growth l u := by
        change R.Rhat u (T.tIn l) (e 0) 0 = T.Rhat l u (T.tIn l) (e 0) 0
        rw [hKin.Rhat_eq _ htin _ huera]
      rwa [heq] at h
    have hΘle : T.Theta l u ≤ 0 := by
      have hθs : 0 < (T.P l).thetaSeed := Real.rpow_pos_of_pos (Real.exp_pos _) _
      have : T.Theta l u = -((T.P l).thetaSeed * T.growth l u) := by
        unfold Tower.TowerData.Theta Tower.TowerData.sgnAmp; rw [ite_eq_right (by omega), hw1]; ring
      rw [this]; nlinarith [mul_nonneg hθs.le hg0]
    have hne := (hTT l hl1 (by omega)).1
    have hsin : Real.sin (T.tauTilt l u) = -(T.xiN l u 0) / ‖T.xiN l u‖ := fan_ident_aux_sin _
    have hNl : 0 < T.N l := TowerEstimates.TowerData.amp_ode_aux_N_pos T l
    have hx0 : (T.xi l u) 0 = T.N l * T.xiN l u 0 := by rfl
    have hnorm : ‖T.xi l u‖ = T.N l * ‖T.xiN l u‖ := by
      change ‖T.N l • T.xiN l u‖ = _; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hNl]
    have hnn : ‖T.xiN l u‖ ≠ 0 := norm_ne_zero_iff.2 hne
    refine hΩ.congr_deriv ?_
    unfold Tower.TowerData.Agrad
    rw [hx0, hnorm, hsin, abs_of_nonpos hΘle]
    field_simp
  have hE1 : ∀ l, 1 ≤ l → l ≤ k →
      HasDerivAt (T.tauTilt l) (-inner ℝ (unitVec (T.xiN l u))
        ((T.Dlt l u) (perp (unitVec (T.xiN l u))))) u := by
    intro l hl1 hl
    obtain ⟨hne, hd⟩ := hTT l hl1 (by omega)
    have hslit : T.zc l u * (starRingEnd ℂ) Complex.I ∈ Complex.slitPlane :=
      fan_ident_aux_slit (T.xiN l u) hne (hτlt l hl1 hl)
    exact hasDerivWithinAt_univ.1
      (Tower.lever_tilt_eq_excursion_aux_rate T l (hd.hasDerivWithinAt (s := Set.univ)) hslit)
  have hR2 : ∀ l, 1 ≤ l → l ≤ k → HasDerivAt (fun x ↦ Real.log (T.Agrad l x))
      (T.aGen l u * T.Aflat4 l * T.Omega l u / (T.N l * T.Theta l u)
        - inner ℝ (unitVec (T.xiN l u)) ((T.Dlt l u) (unitVec (T.xiN l u)))) u := by
    intro l hl1 hl
    obtain ⟨R, hKin, -, hwf, hA4⟩ := hpk l hl1 (by omega)
    obtain ⟨hne, hd⟩ := hTT l hl1 (by omega)
    have hramp : T.tIn l + (T.N (l - 1))⁻¹ ≤ T.t l := hred.ramp_end l hl1 hl
    have htlu : T.t l < u := (hmonoT hl).trans_lt hu.1
    have hu' : u ∈ Ioo (T.tIn l + (T.N (l - 1))⁻¹) (T.t (k + 1)) := ⟨by linarith, hu.2⟩
    obtain ⟨-, -, -, -, hode⟩ := TowerEstimates.TowerData.amp_ode T l hl1 hκ hA4 _ R hKin hwf
    have hΘd := (hode u hu').1
    have hA : T.Aflat l / 2 ≤ T.Agrad l u :=
      ((hT.older k hk u hI l hl1 hl).1.A_window u
        ⟨(htIn_lt l (by omega)).le, le_rfl⟩ (ht_le l hl)).1
    have hΘ0 : T.Theta l u ≠ 0 := by
      intro h0
      have hp := hSF.A_pos l
      unfold Tower.TowerData.Agrad at hA; rw [h0, abs_zero, zero_mul] at hA; linarith
    have hNl : 0 < T.N l := TowerEstimates.TowerData.amp_ode_aux_N_pos T l
    have h := TowerEstimates.TowerData.logAgrad_hasDeriv T l (hd.hasDerivWithinAt (s := Set.univ))
        hΘd.hasDerivWithinAt hne hΘ0 hNl
    refine (hasDerivWithinAt_univ.1 h).congr_deriv ?_
    have hu1 : unitVec (T.xi l u) = unitVec (T.xiN l u) :=
      TowerEstimates.TowerData.logAgrad_hasDeriv_aux_unitVec_smul _ hNl _
    rw [hu1]
    congr 1
    have hperp : perp (T.xi l u) = T.N l • perp (T.xiN l u) := by
      change perp (T.N l • T.xiN l u) = _; exact Tower.frame2D_facts_aux_perp_smul _ _
    have hnorm : ‖T.xi l u‖ = T.N l * ‖T.xiN l u‖ := by
      change ‖T.N l • T.xiN l u‖ = _; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hNl]
    have hnn : ‖T.xiN l u‖ ≠ 0 := norm_ne_zero_iff.2 hne
    unfold Tower.TowerData.aGen
    rw [hperp, hnorm, inner_smul_left]
    simp only [conj_trivial]
    field_simp
  have hxk0 : T.xiN k u ≠ 0 := (hTT k hk (by omega)).1
  have hS : T.Strue k u = -inner ℝ (unitVec (T.xiN k u))
      ((T.Dlt k u - deriv T.ψ u • (Jop : R2 →L[ℝ] R2)) (perp (unitVec (T.xiN k u)))) := by
    have hn : ‖T.xiN k u‖ ≠ 0 := norm_ne_zero_iff.2 hxk0
    unfold Tower.TowerData.Strue unitVec
    rw [one_div, Tower.frame2D_facts_aux_perp_smul, map_smul, inner_smul_left, inner_smul_right,
      sub_apply, smul_apply, TowerEstimates.classM_rates_J_aux]
    simp only [conj_trivial]
    field_simp
  exact ⟨hTT, hR1, hE1, hR2, hsplit, hS⟩

/-- `cos τ = v_1 / ‖v‖` for the tilt `τ` of `v`. -/
private theorem fan_frame_aux_cos (v : R2) (hv : v ≠ 0) :
    Real.cos (Complex.arg ((⟨v 0, v 1⟩ : ℂ) * (starRingEnd ℂ) Complex.I)) = v 1 / ‖v‖ := by
  have h := Tower.lever_tilt_eq_excursion_aux_cos v hv
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  field_simp
  linarith

/-- `unitVec v = (-sin τ, cos τ)` with `τ` the tilt of `v`. -/
theorem fan_frame_aux_unit (v : R2) (hv : v ≠ 0) :
    unitVec v = (-Real.sin (Complex.arg ((⟨v 0, v 1⟩ : ℂ) * (starRingEnd ℂ) Complex.I))) • e 0 +
      Real.cos (Complex.arg ((⟨v 0, v 1⟩ : ℂ) * (starRingEnd ℂ) Complex.I)) • e 1 := by
  rw [fan_ident_aux_sin v, fan_frame_aux_cos v hv]
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  ext i
  fin_cases i <;> simp [unitVec, e] <;> field_simp

/-- The unit shear along `c w` is the unit shear along `w` for `c ≠ 0`. -/
theorem fan_frame_aux_shear_smul (c : ℝ) (hc : c ≠ 0) (w : R2) : Layer.shearCLM (c • w) =
    Layer.shearCLM w := by
  by_cases hw : w = 0
  · simp [hw]
  · have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
    ext x i
    simp only [Layer.shearCLM, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_smul_left, conj_trivial, Tower.frame2D_facts_aux_perp_smul, norm_smul, Real.norm_eq_abs,
        PiLp.smul_apply,
      smul_eq_mul, mul_pow, sq_abs]
    field_simp

/-- The unit shear along `w` maps `x` to `⟨ŵ, x⟩ ŵ^⊥`. -/
theorem fan_frame_aux_shear_apply (w x : R2) (hw : w ≠ 0) :
    Layer.shearCLM w x = inner ℝ (unitVec w) x • perp (unitVec w) := by
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  simp only [Layer.shearCLM, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    unitVec, inner_smul_left, conj_trivial, Tower.frame2D_facts_aux_perp_smul, smul_smul, one_div]
  congr 1
  field_simp

/-- The frame of layer `l`: its unit wave vector in terms of its tilt, and the entries of any matrix
in that frame written with `cos (2 τ)` and `sin (2 τ)`. -/
theorem fan_frame (T : TowerData κ Pr) (l l' : ℕ) (u : ℝ) (h0 : T.xiN l u ≠ 0)
    (h0' : T.xiN l' u ≠ 0)
    (E : R2 →L[ℝ] R2) :
    unitVec (T.xiN l u) = (-Real.sin (T.tauTilt l u)) • e 0 + Real.cos (T.tauTilt l u) • e 1 ∧
    inner ℝ (unitVec (T.xiN l u)) (Layer.shearCLM (T.xi l' u) (perp (unitVec (T.xiN l u)))) =
      -(Real.sin (T.tauTilt l' u - T.tauTilt l u) ^ 2) ∧
    inner ℝ (unitVec (T.xiN l u)) (Layer.shearCLM (T.xi l' u) (unitVec (T.xiN l u))) =
      -(Real.sin (T.tauTilt l' u - T.tauTilt l u) * Real.cos (T.tauTilt l' u - T.tauTilt l u)) ∧
    inner ℝ (unitVec (T.xiN l u)) (E (perp (unitVec (T.xiN l u)))) =
      (inner ℝ (e 0) (E (e 1)) - inner ℝ (e 1) (E (e 0))) / 2
        + (inner ℝ (e 0) (E (e 0)) - inner ℝ (e 1) (E (e 1))) / 2 * Real.sin (2 * T.tauTilt l u)
        - (inner ℝ (e 0) (E (e 1)) + inner ℝ (e 1) (E (e 0))) / 2 * Real.cos (2 * T.tauTilt l u) ∧
    inner ℝ (unitVec (T.xiN l u)) (E (unitVec (T.xiN l u))) =
      (inner ℝ (e 0) (E (e 0)) + inner ℝ (e 1) (E (e 1))) / 2
        - (inner ℝ (e 0) (E (e 0)) - inner ℝ (e 1) (E (e 1))) / 2 * Real.cos (2 * T.tauTilt l u)
        - (inner ℝ (e 0) (E (e 1)) + inner ℝ (e 1) (E (e 0))) / 2 *
          Real.sin (2 * T.tauTilt l u) := by
  have hNl' : 0 < T.N l' := TowerEstimates.TowerData.amp_ode_aux_N_pos T l'
  set s := Real.sin (T.tauTilt l u)
  set c := Real.cos (T.tauTilt l u)
  set s' := Real.sin (T.tauTilt l' u)
  set c' := Real.cos (T.tauTilt l' u)
  have hu : unitVec (T.xiN l u) = (-s) • e 0 + c • e 1 := fan_frame_aux_unit _ h0
  have hu' : unitVec (T.xiN l' u) = (-s') • e 0 + c' • e 1 := fan_frame_aux_unit _ h0'
  have hsh : Layer.shearCLM (T.xi l' u) = Layer.shearCLM (T.xiN l' u) := by
    change Layer.shearCLM (T.N l' • T.xiN l' u) = _
    exact fan_frame_aux_shear_smul _ hNl'.ne' _
  have hu0 : unitVec (T.xiN l u) 0 = -s := by rw [hu]; simp [e]
  have hu1 : unitVec (T.xiN l u) 1 = c := by rw [hu]; simp [e]
  have hu'0 : unitVec (T.xiN l' u) 0 = -s' := by rw [hu']; simp [e]
  have hu'1 : unitVec (T.xiN l' u) 1 = c' := by rw [hu']; simp [e]
  have hp0 : perp (unitVec (T.xiN l u)) 0 = -c := by
    rw [(Tower.frame2D_facts_aux_perp_coord _).1, hu1]
  have hp1 : perp (unitVec (T.xiN l u)) 1 = -s := by
    rw [(Tower.frame2D_facts_aux_perp_coord _).2, hu0]
  have hp'0 : perp (unitVec (T.xiN l' u)) 0 = -c' := by
    rw [(Tower.frame2D_facts_aux_perp_coord _).1, hu'1]
  have hp'1 : perp (unitVec (T.xiN l' u)) 1 = -s' := by
    rw [(Tower.frame2D_facts_aux_perp_coord _).2, hu'0]
  have hE : ∀ x : R2, E x = (x 0) • E (e 0) + (x 1) • E (e 1) := by
    intro x
    have hx : x = (x 0) • e 0 + (x 1) • e 1 := by ext i; fin_cases i <;> simp [e]
    conv_lhs => rw [hx]
    rw [map_add, map_smul, map_smul]
  have hsd : Real.sin (T.tauTilt l' u - T.tauTilt l u) = s' * c - c' * s := by rw [Real.sin_sub]
  have hcd : Real.cos (T.tauTilt l' u - T.tauTilt l u) = c' * c + s' * s := by rw [Real.cos_sub]
  have h2s : Real.sin (2 * T.tauTilt l u) = 2 * s * c := by rw [Real.sin_two_mul]
  have h2c : Real.cos (2 * T.tauTilt l u) = c ^ 2 - s ^ 2 := by
    rw [Real.cos_two_mul, Real.cos_sq']; ring
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  refine ⟨hu, ?_, ?_, ?_, ?_⟩
  · rw [hsh, fan_frame_aux_shear_apply _ _ h0', inner_smul_right,
        BoussinesqBlowup.inner_coord,
      BoussinesqBlowup.inner_coord, hu'0, hu'1, hp0, hp1, hu0, hu1, hp'0, hp'1, hsd]
    ring
  · rw [hsh, fan_frame_aux_shear_apply _ _ h0', inner_smul_right,
        BoussinesqBlowup.inner_coord,
      BoussinesqBlowup.inner_coord, hu'0, hu'1, hu0, hu1, hp'0, hp'1, hsd, hcd]
    ring
  · rw [hE (perp (unitVec (T.xiN l u))), hp0, hp1, inner_add_right, inner_smul_right,
        inner_smul_right,
      hu, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
        inner_smul_left, h2s, h2c]
    simp only [conj_trivial, neg_mul]
    linear_combination (inner ℝ (e 0) (E (e 1)) - inner ℝ (e 1) (E (e 0))) / 2 * hsc
  · rw [hE (unitVec (T.xiN l u)), hu0, hu1, inner_add_right, inner_smul_right, inner_smul_right,
      hu, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
        inner_smul_left, h2s, h2c]
    simp only [conj_trivial, neg_mul]
    linear_combination (inner ℝ (e 0) (E (e 0)) + inner ℝ (e 1) (E (e 1))) / 2 * hsc

/-- A weighted bound of order `n + 1` gives a weighted bound of order `n` on the derivative, with
shifted weights. -/
theorem fan_kit_aux_deriv {F : ℝ} {W : ℕ → ℝ} {n : ℕ} {f : ℝ → ℝ} {a b : ℝ}
    (hF : Kit.Weight.Bdd F W (n + 1) f (Icc a b)) :
      Kit.Weight.Bdd F (fun m ↦ W (m + 1)) n (derivWithin f (Icc a b)) (Icc a b) := by
  intro m hm x hx
  have h := hF (m + 1) (by omega) x hx
  rwa [iteratedDerivWithin_succ'] at h

/-- Weighted bounds on `f` give weighted bounds on `sin f` and `cos f` for submultiplicative
weights. -/
theorem fan_kit_aux_sincos {K F : ℝ} {W : ℕ → ℝ} {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hW : Kit.Weight.SubMult K W)
    (hW0 : 1 ≤ W 0) (hfC : ContDiffOn ℝ ∞ f (Icc a b)) (hF0 : 0 ≤ F) :
    ∀ n, Kit.Weight.Bdd F W n f (Icc a b) →
      Kit.Weight.Bdd (F * ((F + 1) * (2 ^ n * K * (F ^ 2 + 1) + 1) ^ n)) W n
        (fun x ↦ Real.sin (f x)) (Icc a b) ∧
      Kit.Weight.Bdd ((F + 1) * (2 ^ n * K * (F ^ 2 + 1) + 1) ^ n) W n (fun x ↦ Real.cos (f x))
        (Icc a b) := by
  have hK := hW.K_pos
  have hU := uniqueDiffOn_Icc hab
  have hdf : ∀ x ∈ Icc a b, HasDerivWithinAt f (derivWithin f (Icc a b) x) (Icc a b) x := fun x hx ↦
    ((hfC.differentiableOn (by simp)) x hx).hasDerivWithinAt
  have hdS : ∀ x ∈ Icc a b, HasDerivWithinAt (fun x ↦ Real.sin (f x))
      (Real.cos (f x) * derivWithin f (Icc a b) x) (Icc a b) x := fun x hx ↦ (hdf x hx).sin
  have hdC : ∀ x ∈ Icc a b, HasDerivWithinAt (fun x ↦ Real.cos (f x))
      (-(Real.sin (f x)) * derivWithin f (Icc a b) x) (Icc a b) x := fun x hx ↦ by
    have := (hdf x hx).cos; simpa [neg_mul] using this
  have hSC : ContDiffOn ℝ ∞ (fun x ↦ Real.sin (f x)) (Icc a b) :=
    Real.contDiff_sin.comp_contDiffOn hfC
  have hCC : ContDiffOn ℝ ∞ (fun x ↦ Real.cos (f x)) (Icc a b) :=
    Real.contDiff_cos.comp_contDiffOn hfC
  have hnSC : ContDiffOn ℝ ∞ (fun x ↦ -Real.sin (f x)) (Icc a b) := hSC.neg
  have hdfC : ContDiffOn ℝ ∞ (derivWithin f (Icc a b)) (Icc a b) :=
    hfC.derivWithin hU (by norm_cast)
  intro n
  induction n with
  | zero =>
    intro hF
    have h0f : ∀ x ∈ Icc a b, |f x| ≤ F * W 0 := fun x hx ↦ by simpa using hF 0 (by omega) x hx
    simp only [pow_zero, mul_one]
    constructor
    · intro m hm x hx
      have hm0 : m = 0 := by omega
      subst hm0
      simp only [iteratedDerivWithin_zero]
      calc |Real.sin (f x)| ≤ |f x| := Real.abs_sin_le_abs
        _ ≤ F * W 0 := h0f x hx
        _ ≤ F * (F + 1) * W 0 := by
          nlinarith [mul_nonneg (mul_nonneg hF0 hF0) (by linarith : (0 : ℝ) ≤ W 0)]
    · intro m hm x _
      have hm0 : m = 0 := by omega
      subst hm0
      simp only [iteratedDerivWithin_zero]
      calc |Real.cos (f x)| ≤ 1 := Real.abs_cos_le_one _
        _ ≤ (F + 1) * W 0 := by nlinarith
  | succ n ih =>
    intro hF
    have hFn : Kit.Weight.Bdd F W n f (Icc a b) := fun m hm x hx ↦ hF m (by omega) x hx
    obtain ⟨hS, hC⟩ := ih hFn
    have hF' : Kit.Weight.Bdd F (fun m ↦ W (m + 1)) n (derivWithin f (Icc a b)) (Icc a b) :=
      fan_kit_aux_deriv hF
    set c : ℝ := (F + 1) * (2 ^ n * K * (F ^ 2 + 1) + 1) ^ n with hc
    have hc1 : 1 ≤ c := by
      have : (1 : ℝ) ≤ (2 ^ n * K * (F ^ 2 + 1) + 1) ^ n :=
        one_le_pow₀
          (by nlinarith [mul_nonneg (mul_nonneg (pow_pos two_pos n).le hK.le)
               (by positivity : (0 : ℝ) ≤ F ^ 2 + 1)])
      nlinarith
    have h0f : ∀ x ∈ Icc a b, |f x| ≤ F * W 0 := fun x hx ↦ by simpa using hF 0 (by omega) x hx
    have hP1 := Kit.Weight.Bdd.mul_shift hab hW (hCC.of_le (by norm_cast; exact le_top))
        (hdfC.of_le (by norm_cast; exact le_top)) hC hF'
    have hSn : Kit.Weight.Bdd (F * c) W n (fun x ↦ -Real.sin (f x)) (Icc a b) := by
      intro m hm x hx
      have := hS m hm x hx
      rwa [iteratedDerivWithin_fun_neg, abs_neg]
    have hP2 := Kit.Weight.Bdd.mul_shift hab hW (hnSC.of_le (by norm_cast; exact le_top))
        (hdfC.of_le (by norm_cast; exact le_top)) hSn hF'
    set c' : ℝ := (F + 1) * (2 ^ (n + 1) * K * (F ^ 2 + 1) + 1) ^ (n + 1) with hc'
    set g : ℝ := 2 ^ (n + 1) * K * (F ^ 2 + 1) + 1 with hg
    have hg1 : (1 : ℝ) ≤ g := by cas
    have hbase : 2 ^ n * K * (F ^ 2 + 1) + 1 ≤ g := by
      have h2n : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := pow_le_pow_right₀ one_le_two (Nat.le_succ n)
      have hm :=
        mul_le_mul_of_nonneg_right h2n (mul_nonneg hK.le (by positivity : (0 : ℝ) ≤ F ^ 2 + 1))
      calc 2 ^ n * K * (F ^ 2 + 1) + 1 = 2 ^ n * (K * (F ^ 2 + 1)) + 1 := by ring
        _ ≤ 2 ^ (n + 1) * (K * (F ^ 2 + 1)) + 1 := by linarith
        _ = g := by rw [hg]; ring
    have hcg : g * c ≤ c' := by
      have h2 : (2 ^ n * K * (F ^ 2 + 1) + 1) ^ n ≤ g ^ n :=
        pow_le_pow_left₀ (by positivity) hbase n
      calc g * c = (F + 1) * (g * (2 ^ n * K * (F ^ 2 + 1) + 1) ^ n) := by rw [hc]; ring
        _ ≤ (F + 1) * (g * g ^ n) := by
            apply mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left h2 (by linarith)) (by linarith)
        _ = c' := by rw [hc', ← pow_succ']
    have hA : 2 ^ n * K * c * F ≤ F * c' := by
      have : 2 ^ n * K ≤ g := by nlinarith
      calc 2 ^ n * K * c * F = F * (2 ^ n * K * c) := by ring
        _ ≤ F * (g * c) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (by linarith)) hF0
        _ ≤ F * c' := mul_le_mul_of_nonneg_left hcg hF0
    have hA2 : 2 ^ n * K * (F * c) * F ≤ c' := by
      have : 2 ^ n * K * F ^ 2 ≤ g := by nlinarith
      calc 2 ^ n * K * (F * c) * F = (2 ^ n * K * F ^ 2) * c := by ring
        _ ≤ g * c := mul_le_mul_of_nonneg_right this (by linarith)
        _ ≤ c' := hcg
    have hcc' : c ≤ c' := le_trans (by nlinarith) hcg
    constructor
    · refine Kit.Weight.Bdd.of_deriv hab hdS ?_ (fun x hx ↦
          (Real.abs_sin_le_abs.trans ((h0f x hx).trans ?_)))
      · intro m hm x hx
        exact (hP1 m hm x hx).trans (mul_le_mul_of_nonneg_right hA (hW.pos _).le)
      · have : F ≤ F * c' := by nlinarith
        nlinarith [hW.pos 0]
    · refine Kit.Weight.Bdd.of_deriv hab hdC ?_ (fun x _ ↦ ?_)
      · intro m hm x hx
        exact (hP2 m hm x hx).trans (mul_le_mul_of_nonneg_right hA2 (hW.pos _).le)
      · calc |Real.cos (f x)| ≤ 1 := Real.abs_cos_le_one _
          _ ≤ c' * W 0 := by nlinarith

/-- A solution of `q' = h q` with weighted bounds on `h` and a bound on `q` has weighted bounds of
the same order. -/
theorem fan_kit_aux_ode {K H Q : ℝ} {W : ℕ → ℝ} {q h : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hW : Kit.Weight.SubMult K W)
    (hqC : ContDiffOn ℝ ∞ q (Icc a b)) (hhC : ContDiffOn ℝ ∞ h (Icc a b))
    (hq : ∀ x ∈ Icc a b, HasDerivWithinAt q (h x * q x) (Icc a b) x) (hH : 0 ≤ H)
    (h0 : ∀ x ∈ Icc a b, |q x| ≤ Q * W 0) (n : ℕ)
    (hh : ∀ m, m + 1 ≤ n → ∀ x ∈ Icc a b, |iteratedDerivWithin m h (Icc a b) x| ≤ H * W (m + 1)) :
    Kit.Weight.Bdd (Q * (2 ^ n * K * H + 1) ^ n) W n q (Icc a b) := by
  rcases n with _ | n
  · intro m hm x hx
    have hm0 : m = 0 := by omega
    subst hm0
    simpa using h0 x hx
  · have hh' : Kit.Weight.Bdd H (fun m ↦ W (m + 1)) n h (Icc a b) := fun m hm x hx ↦
        hh m (by omega) x hx
    have h1 := fan_kit_aux_ode1 hab hW hqC hhC hq hH h0 n hh'
    have hK := hW.K_pos
    have hQ : 0 ≤ Q := by
      have := (abs_nonneg _).trans (h0 a ⟨le_rfl, hab.le⟩)
      exact nonneg_of_mul_nonneg_left this (hW.pos 0)
    refine fun m hm x hx ↦ (h1 m hm x hx).trans (mul_le_mul_of_nonneg_right ?_ (hW.pos m).le)
    apply mul_le_mul_of_nonneg_left _ hQ
    apply pow_le_pow_left₀ (by positivity)
    have h2n : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := pow_le_pow_right₀ one_le_two (Nat.le_succ n)
    nlinarith [mul_le_mul_of_nonneg_right h2n (mul_nonneg hK.le hH)]

/-- Bounds on every subinterval of `(c, b₀)` give the bound within `[0, ∞)` on `[c, b₀)`. -/
theorem fan_kit_aux_glue {f : ℝ → ℝ} {a₀ c b₀ B : ℝ} {i : ℕ} (ha : 0 ≤ a₀)
    (hac : a₀ < c) (hcb : c < b₀)
    (hf : ContDiffOn ℝ ∞ f (Icc a₀ b₀))
    (hB : ∀ a b, c < a → a < b → b < b₀ →
      ∀ x ∈ Icc a b, |iteratedDerivWithin i f (Icc a b) x| ≤ B) :
    ∀ x ∈ Ico c b₀, |iteratedDerivWithin i f (Ici 0) x| ≤ B := by
  set g : ℝ → ℝ := fun y ↦ iteratedDerivWithin i f (Icc a₀ b₀) y
  have hgc : ContinuousOn g (Icc a₀ b₀) :=
    hf.continuousOn_iteratedDerivWithin (by norm_cast; exact le_top)
      (uniqueDiffOn_Icc (hac.trans hcb))
  have hev : ∀ y ∈ Ioo a₀ b₀, Icc a₀ b₀ =ᶠ[nhds y] Ici 0 := by
    intro y hy
    have h1 : Ioo a₀ b₀ ∈ nhds y := Ioo_mem_nhds hy.1 hy.2
    filter_upwards [h1] with z hz
    simp only [eq_iff_iff]
    exact ⟨fun _ ↦ (ha.trans hz.1.le : (0 : ℝ) ≤ z), fun _ ↦ ⟨hz.1.le, hz.2.le⟩⟩
  have hgI : ∀ y ∈ Ioo a₀ b₀, iteratedDerivWithin i f (Ici 0) y = g y := fun y hy ↦
    (iteratedDerivWithin_congr_set (hev y hy) i).symm
  have hint : ∀ x ∈ Ioo c b₀, |g x| ≤ B := by
    intro x hx
    set a := (c + x) / 2
    set b := (x + b₀) / 2
    have hca : c < a := by simp only [a]; linarith [hx.1]
    have hab : a < b := by simp only [a, b]; linarith [hx.1, hx.2]
    have hbb : b < b₀ := by simp only [b]; linarith [hx.2]
    have hxab : x ∈ Icc a b :=
      ⟨by simp only [a]; linarith [hx.1], by simp only [b]; linarith [hx.2]⟩
    have h := hB a b hca hab hbb x hxab
    rwa [iteratedDerivWithin_Icc_subset hab (by linarith) hbb.le hf hxab] at h
  intro x hx
  rcases eq_or_lt_of_le hx.1 with heq | hlt
  · subst heq
    rw [hgI c ⟨hac, hcb⟩]
    have hcw : ContinuousWithinAt g (Ioo c b₀) c :=
      ((hgc c ⟨hac.le, hcb.le⟩).mono (fun y hy ↦ ⟨(hac.trans hy.1).le, hy.2.le⟩))
    have hmem : c ∈ closure (Ioo c b₀) := by rw [closure_Ioo hcb.ne]; exact ⟨le_rfl, hcb.le⟩
    have : (nhdsWithin c (Ioo c b₀)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hmem
    have hlim : Filter.Tendsto (fun y ↦ |g y|) (nhdsWithin c (Ioo c b₀)) (nhds |g c|) :=
      (continuous_abs.tendsto _).comp hcw.tendsto
    exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun y hy ↦ hint y hy)
  · rw [hgI x ⟨hac.trans hlt, hx.2⟩]; exact hint x ⟨hlt, hx.2⟩

/-- Row bounds within `[0, ∞)` give a weighted bound on a subinterval. -/
theorem fan_kit_aux_read {f : ℝ → ℝ} {a₀ b₀ a b F : ℝ} {W : ℕ → ℝ} {n : ℕ}
    (hf : ContDiffOn ℝ ∞ f (Icc a₀ b₀)) (h₀ : 0 ≤ a₀) (ha : a₀ < a) (hab : a < b) (hb : b < b₀)
    (hrow : ∀ i ≤ n, ∀ x ∈ Icc a b, |iteratedDerivWithin i f (Ici 0) x| ≤ F * W i) :
    Kit.Weight.Bdd F W n f (Icc a b) := by
  intro i hi x hx
  have hev : Icc a₀ b₀ =ᶠ[nhds x] Ici 0 := by
    have h1 : Ioo a₀ b₀ ∈ nhds x := Ioo_mem_nhds (by linarith [hx.1]) (by linarith [hx.2])
    filter_upwards [h1] with z hz
    simp only [eq_iff_iff]
    exact ⟨fun _ ↦ (h₀.trans hz.1.le : (0 : ℝ) ≤ z), fun _ ↦ ⟨hz.1.le, hz.2.le⟩⟩
  rw [iteratedDerivWithin_Icc_subset hab ha.le hb.le hf hx, iteratedDerivWithin_congr_set hev]
  exact hrow i hi x hx

/-- Row bounds within `[0, ∞)` give the same bounds within a subinterval, for vector valued
functions. -/
theorem fan_kit_aux_readE {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F}
    {a₀ b₀ a b : ℝ}
    {B : ℕ → ℝ} {n : ℕ} (hf : ContDiffOn ℝ ∞ f (Icc a₀ b₀)) (h₀ : 0 ≤ a₀) (ha : a₀ < a)
    (hab : a < b) (hb : b < b₀)
    (hrow : ∀ i ≤ n, ∀ x ∈ Icc a b, ‖iteratedDerivWithin i f (Ici 0) x‖ ≤ B i) :
    ∀ i ≤ n, ∀ x ∈ Icc a b, ‖iteratedDerivWithin i f (Icc a b) x‖ ≤ B i := by
  intro i hi x hx
  have hev : Icc a₀ b₀ =ᶠ[nhds x] Ici 0 := by
    have h1 : Ioo a₀ b₀ ∈ nhds x := Ioo_mem_nhds (by linarith [hx.1]) (by linarith [hx.2])
    filter_upwards [h1] with z hz
    simp only [eq_iff_iff]
    exact ⟨fun _ ↦ (h₀.trans hz.1.le : (0 : ℝ) ≤ z), fun _ ↦ ⟨hz.1.le, hz.2.le⟩⟩
  rw [iteratedDerivWithin_Icc_subset hab ha.le hb.le hf hx, iteratedDerivWithin_congr_set hev]
  exact hrow i hi x hx

/-- A monotone family of properties with a witness for each index has one witness for all indices up
to `n`. -/
theorem fan_kit_aux_finmax (P : ℕ → ℝ → Prop) (hmono : ∀ i C C', C ≤ C' → P i C → P i C')
    (h : ∀ i, ∃ C, P i C)
    (n : ℕ) : ∃ C, 0 ≤ C ∧ ∀ i ≤ n, P i C := by
  induction n with
  | zero =>
    obtain ⟨C, hC⟩ := h 0
    exact ⟨max C 0, le_max_right _ _, fun i hi ↦ by grind⟩
  | succ n ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    obtain ⟨C', hC'⟩ := h (n + 1)
    refine ⟨max C C', hC0.trans (le_max_left _ _), fun i hi ↦ ?_⟩
    rcases Nat.lt_or_ge i (n + 1) with hlt | hge
    · exact hmono i C _ (le_max_left _ _) (hC i (by omega))
    · have : i = n + 1 := by omega
      subst this; exact hmono _ C' _ (le_max_right _ _) hC'

/-- The iterated derivative of a difference is the difference of the iterated derivatives. -/
theorem fan_kit_aux_dsub {f g : ℝ → ℝ} {s : Set ℝ} {x : ℝ} {n : ℕ} (hx : x ∈ s)
    (h : UniqueDiffOn ℝ s)
    (hf : ContDiffWithinAt ℝ n f s x) (hg : ContDiffWithinAt ℝ n g s x) :
    iteratedDerivWithin n (fun z ↦ f z - g z) s x = iteratedDerivWithin n f s x -
      iteratedDerivWithin n g s x :=
  iteratedDerivWithin_sub hx h hf hg

/-- The constant of `fan_kit_aux_sincos` is monotone in `F`. -/
theorem fan_kit_aux_cmono (a : ℕ) {K F G : ℝ} (hK : 0 ≤ K) (hF : 0 ≤ F) (hFG : F ≤ G) :
    (F + 1) * (2 ^ a * K * (F ^ 2 + 1) + 1) ^ a ≤ (G + 1) * (2 ^ a * K * (G ^ 2 + 1) + 1) ^ a := by
  have h1 : F ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ hF hFG 2
  have h2 : 2 ^ a * K * (F ^ 2 + 1) + 1 ≤ 2 ^ a * K * (G ^ 2 + 1) + 1 := by
    nlinarith [mul_nonneg (pow_pos two_pos a).le hK]
  have h3 : (0 : ℝ) ≤ 2 ^ a * K * (F ^ 2 + 1) + 1 := by positivity
  exact mul_le_mul (by linarith) (pow_le_pow_left₀ h3 h2 a) (pow_nonneg h3 a) (by linarith)

/-- The site gradient of layer `l'` is the difference of the background gradients of layers `l' + 1`
and `l'`. -/
private theorem fan_kit_aux_siteD_eq (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T) (k : ℕ)
    (l' : ℕ) :
    ∀ s ∈ Icc (T.t l') (T.t (k + 1)),
      Reg.siteD T l' s = (T.bg (l' + 1) (T.t (k + 1))).D s - (T.bg l' (T.t (k + 1))).D s := by
  intro s hs
  have hSF := staircase_facts NStar Cg T hT
  obtain ⟨Cε, -, hjets⟩ := hT.jets
  have hsT : s < T.Tstar := lt_of_le_of_lt hs.2 (hSF.t_lt (k + 1))
  have ht_le : ∀ i, i ≤ l' → T.t i ≤ s := fun i hi ↦ (hSF.t_strictMono.monotone hi).trans hs.1
  have hdu : ∀ i ∈ Finset.range (l' + 1), DifferentiableAt ℝ (T.uL i s) 0 := fun i hi ↦
    (hjets i s (ht_le i (by have := Finset.mem_range.1 hi; omega)) hsT).diffu
  have hdu' : ∀ i ∈ Finset.range l', DifferentiableAt ℝ (T.uL i s) 0 := fun i hi ↦
    hdu i (Finset.mem_range.2 (by have := Finset.mem_range.1 hi; omega))
  have hev : T.uSt s =ᶠ[nhds 0] ⇑((deriv T.ψ s) • Jop) := by
    filter_upwards [Metric.ball_mem_nhds (0 : R2) (by norm_num : (0 : ℝ) < 2)] with y hy
    rw [smul_apply, Tower.TowerData.uSt,
      TowerEstimates.TowerData.steering_site_gradient_aux2 Pr.H Pr.hH y (by simpa using hy)]
  have hdSt : DifferentiableAt ℝ (T.uSt s) 0 :=
    ((deriv T.ψ s) • Jop).differentiableAt.congr_of_eventuallyEq hev
  have hU : ∀ m, (T.bg m (T.t (k + 1))).U s = fun x ↦ T.uSt s x + ∑ i ∈ Finset.range m,
      T.uL i s x := by
    intro m; funext x; simp [Tower.TowerData.bg, Tower.TowerData.Ult, min_eq_left hs.2]
  simp only [Background.D, hU, Reg.siteD]
  rw [fderiv_fun_add hdSt (DifferentiableAt.fun_sum hdu), fderiv_fun_sum hdu,
    fderiv_fun_add hdSt (DifferentiableAt.fun_sum hdu'), fderiv_fun_sum hdu', Finset.sum_range_succ]
  abel

/-- The unit shear along `(-sin τ, cos τ)` is smooth in `τ`. -/
theorem fan_kit_aux_dyad_smooth : ContDiff ℝ ∞ (fun τ : ℝ ↦
    (innerSL ℝ ((-Real.sin τ) • e 0 + Real.cos τ • e 1 : R2)).smulRight
      (perp ((-Real.sin τ) • e 0 + Real.cos τ • e 1))) := by
  have hu : ContDiff ℝ ∞ (fun τ : ℝ ↦ ((-Real.sin τ) • e 0 + Real.cos τ • e 1 : R2)) :=
    (Real.contDiff_sin.neg.smul contDiff_const).add (Real.contDiff_cos.smul contDiff_const)
  have hp : ContDiff ℝ ∞ (fun τ : ℝ ↦ perp (((-Real.sin τ) • e 0 + Real.cos τ • e 1 : R2))) := by
    have : (fun τ : ℝ ↦ perp (((-Real.sin τ) • e 0 + Real.cos τ • e 1 : R2))) =
        fun τ ↦ (-Real.cos τ) • e 0 + (-Real.sin τ) • e 1 := by
      funext τ; ext i; fin_cases i <;> simp [perp, e]
    rw [this]
    exact (Real.contDiff_cos.neg.smul contDiff_const).add
        (Real.contDiff_sin.neg.smul contDiff_const)
  have hL : ContDiff ℝ ∞ (fun τ : ℝ ↦ innerSL ℝ ((-Real.sin τ) • e 0 + Real.cos τ • e 1 : R2)) :=
    (innerSL ℝ : R2 →L[ℝ] R2 →L[ℝ] ℝ).contDiff.comp hu
  exact (ContinuousLinearMap.smulRightL ℝ R2 R2).isBoundedBilinearMap.contDiff.comp₂ hL hp

/-- The site gradient of a built layer is smooth in time on its stage. -/
theorem fan_kit_aux_siteD_smooth (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (k l' : ℕ) (hl'k : l' ≤ k) (a₂ : ℝ)
    (ha₂k : T.t l' ≤ a₂) :
    ContDiffOn ℝ ∞ (Reg.siteD T l') (Icc a₂ (T.t (k + 1))) := by
  have hSF := staircase_facts NStar Cg T hT
  have hIk : T.t (k + 1) ∈ T.I (k + 1) := ⟨le_rfl, (hSF.t_strictMono (Nat.lt_succ_self _)).le⟩
  have hD1 := (bg_coeff_smooth NStar Cg hNuni T hT (l' + 1) (k + 1) (by omega) (T.t (k + 1)) hIk).1
  have hD0 := (bg_coeff_smooth NStar Cg hNuni T hT l' (k + 1) (by omega) (T.t (k + 1)) hIk).1
  have hin1 : Icc a₂ (T.t (k + 1)) ⊆ Icc (T.tIn (l' + 1)) (T.t (k + 1)) :=
    Icc_subset_Icc
      (by rw [show T.tIn (l' + 1) = T.t (l' + 1 - 1) from rfl,
           show l' + 1 - 1 = l' by omega]; exact ha₂k) le_rfl
  have hin0 : Icc a₂ (T.t (k + 1)) ⊆ Icc (T.tIn l') (T.t (k + 1)) :=
    Icc_subset_Icc ((hSF.t_strictMono.monotone (show l' - 1 ≤ l' by omega)).trans ha₂k) le_rfl
  have hsub₂s : Icc a₂ (T.t (k + 1)) ⊆ Icc (T.t l') (T.t (k + 1)) := Icc_subset_Icc ha₂k le_rfl
  refine ((hD1.mono hin1).sub (hD0.mono hin0)).congr fun s hs ↦ ?_
  exact fan_kit_aux_siteD_eq NStar Cg T hT k l' s (hsub₂s hs)

/-- A bilinear form in coordinates. -/
theorem fan_kit_aux_quad (E : R2 →L[ℝ] R2) (v w : R2) :
    inner ℝ v (E w) = v 0 * (w 0 * inner ℝ (e 0) (E (e 0)) + w 1 * inner ℝ (e 0) (E (e 1))) +
      v 1 * (w 0 * inner ℝ (e 1) (E (e 0)) + w 1 * inner ℝ (e 1) (E (e 1))) := by
  have hw : w = (w 0) • e 0 + (w 1) • e 1 := by ext i; fin_cases i <;> simp [e]
  conv_lhs => rw [hw]
  rw [map_add, map_smul, map_smul, BoussinesqBlowup.inner_coord]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, BoussinesqBlowup.inner_coord]
  simp [e]

/-- The iterated derivatives of a matrix entry are at most those of the matrix. -/
theorem fan_kit_aux_entry {E : ℝ → (R2 →L[ℝ] R2)} {s : Set ℝ} {x : ℝ} {n : ℕ}
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hE : ContDiffWithinAt ℝ n E s x) (i j : Fin 2) :
    |iteratedDerivWithin n (fun t ↦ inner ℝ (e i) (E t (e j))) s x| ≤
        ‖iteratedDerivWithin n E s x‖ := by
  set L : (R2 →L[ℝ] R2) →L[ℝ] ℝ :=
    (innerSL ℝ (e i : R2)).comp ((ContinuousLinearMap.apply ℝ R2 (e j))) with hL
  have hfun : (fun t ↦ inner ℝ (e i) (E t (e j))) = fun t ↦ L (E t) := by rfl
  rw [hfun, Layer.timeRows_Xt_aux_clm L hE hs hx]
  have hei : ‖(e i : R2)‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [e]
  have hej : ‖(e j : R2)‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [e]
  calc |L (iteratedDerivWithin n E s x)| =
        ‖L (iteratedDerivWithin n E s x)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖L‖ * ‖iteratedDerivWithin n E s x‖ := L.le_opNorm _
    _ ≤ 1 * ‖iteratedDerivWithin n E s x‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        rw [hL]
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        have h1 : ‖innerSL ℝ (e i : R2)‖ ≤ 1 := by rw [innerSL_apply_norm, hei]
        have h2 : ‖ContinuousLinearMap.apply ℝ R2 (e j)‖ ≤ 1 := by
          refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
          rw [ContinuousLinearMap.apply_apply, one_mul]
          calc ‖f (e j)‖ ≤ ‖f‖ * ‖(e j : R2)‖ := f.le_opNorm _
            _ = ‖f‖ := by rw [hej, mul_one]
        calc ‖innerSL ℝ (e i : R2)‖ * ‖ContinuousLinearMap.apply ℝ R2 (e j)‖ ≤ 1 * 1 :=
              mul_le_mul h1 h2 (ContinuousLinearMap.opNorm_nonneg _) zero_le_one
          _ = 1 := one_mul _
    _ = ‖iteratedDerivWithin n E s x‖ := one_mul _

/-- The wave vectors up to `k + 1` do not vanish on stage `k`. -/
theorem fan_kit_aux_xi_ne (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T)
    (k : ℕ) (hk : 1 ≤ k) :
    ∀ l, 1 ≤ l → l ≤ k + 1 → ∀ y ∈ Icc (T.tIn l) (T.t (k + 1)), T.xiN l y ≠ 0 := by
  intro l hl1 hl y hy
  have hSF := staircase_facts NStar Cg T hT
  have hk1 : 1 ≤ k + 1 := by omega
  have hIk1 : T.t (k + 1) ∈ T.I (k + 1) := ⟨le_rfl, (hSF.t_strictMono (Nat.lt_succ_self _)).le⟩
  obtain ⟨-, -, ⟨R, hK, -, K, hS4, -, -⟩, -⟩ := hT.older (k + 1) hk1 (T.t (k + 1)) hIk1 l hl1 hl
  exact (TowerEstimates.TowerData.xiN_transport T l hl1 (T.t (k + 1)) R hK hS4.wf).2.2 y hy

/-- The base layer's site gradient is exactly its shear. -/
theorem fan_kit_aux_err_base (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T)
    (y : ℝ) (hy : 0 ≤ y) :
    Reg.siteD T 0 y - T.Omega 0 y • Layer.shearCLM (T.xi 0 y) = 0 := by
  have hκ := hT.klog.1
  have h := (TowerEstimates.TowerData.siteJets_base T hT.base (fun _ ↦ (0 : ℝ)) rfl y hy).vel
  rw [zero_mul] at h
  have h0 := norm_le_zero_iff.1 h
  have hsh : Layer.shearCLM (T.xi 0 y) =
      ContinuousLinearMap.smulRight (innerSL ℝ (‖T.xi 0 y‖⁻¹ • T.xi 0 y))
        (perp (‖T.xi 0 y‖⁻¹ • T.xi 0 y)) := by
    ext x i
    simp only [Layer.shearCLM, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_smul_left, conj_trivial, Tower.frame2D_facts_aux_perp_smul, smul_smul,
        PiLp.smul_apply, smul_eq_mul]
    ring
  rw [Reg.siteD, hsh]
  exact h0

/-- `⟨v̂, J v̂⟩ = 0`. -/
theorem fan_kit_aux_Jdiag (v : R2) : inner ℝ (unitVec v) (Jop (unitVec v)) = 0 := by
  rw [TowerEstimates.classM_rates_J_aux, Tower.frame2D_facts_aux_inner_self_perp]

/-- `⟨v̂, J v̂^⊥⟩ = -1`. -/
theorem fan_kit_aux_Jframe (v : R2) (hv : v ≠ 0) :
    inner ℝ (unitVec v) (Jop (perp (unitVec v))) = -1 := by
  rw [TowerEstimates.classM_rates_J_aux, Layer.perp_perp,
      inner_neg_right,
    real_inner_self_eq_norm_sq, Tower.frame2D_facts_aux_unit_norm v hv]
  norm_num

/-- The deviation of a layer's site gradient from its shear is smooth in time. -/
theorem fan_kit_aux_err_smooth (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (k : ℕ) (hk : 1 ≤ k) (l' : ℕ) (hl'k : l' ≤ k)
    (a₂ : ℝ) (ha₂k : T.t l' ≤ a₂)
    (hτ : ContDiffOn ℝ ∞ (T.tauTilt l') (Icc a₂ (T.t (k + 1))))
    (hΩ : ContDiffOn ℝ ∞ (T.Omega l') (Icc a₂ (T.t (k + 1)))) :
    ContDiffOn ℝ ∞ (fun s ↦ Reg.siteD T l' s - T.Omega l' s • Layer.shearCLM (T.xi l' s))
      (Icc a₂ (T.t (k + 1))) := by
  have hSF := staircase_facts NStar Cg T hT
  have hsub₂s : Icc a₂ (T.t (k + 1)) ⊆ Icc (T.t l') (T.t (k + 1)) := Icc_subset_Icc ha₂k le_rfl
  have hsite : ContDiffOn ℝ ∞ (Reg.siteD T l') (Icc a₂ (T.t (k + 1))) :=
    fan_kit_aux_siteD_smooth NStar Cg hNuni T hT k l' hl'k a₂ ha₂k
  have hne' : ∀ s ∈ Icc a₂ (T.t (k + 1)), T.xiN l' s ≠ 0 := by
    intro s hs
    have hsI := hsub₂s hs
    rcases Nat.eq_zero_or_pos l' with h0 | hpos'
    · subst h0; intro h
      have h1 := (TowerEstimates.TowerData.RInputs.prelim_aux_base_data T s).1
      rw [h, norm_zero] at h1; exact zero_ne_one h1
    · exact fan_kit_aux_xi_ne NStar Cg T hT k hk l' hpos' (by omega) s
        ⟨(hSF.t_strictMono.monotone (show l' - 1 ≤ l' by omega)).trans hsI.1, hsI.2⟩
  set dy : ℝ → (R2 →L[ℝ] R2) := fun τ ↦
    (innerSL ℝ ((-Real.sin τ) • e 0 + Real.cos τ • e 1 : R2)).smulRight
      (perp ((-Real.sin τ) • e 0 + Real.cos τ • e 1)) with hdydef
  have hdy : ∀ s ∈ Icc a₂ (T.t (k + 1)), Layer.shearCLM (T.xi l' s) = dy (T.tauTilt l' s) := by
    intro s hs
    obtain ⟨hu, -⟩ := fan_frame T l' l' s (hne' s hs) (hne' s hs) 0
    have hN : 0 < T.N l' := TowerEstimates.TowerData.amp_ode_aux_N_pos T l'
    rw [show T.xi l' s = T.N l' • T.xiN l' s from rfl, fan_frame_aux_shear_smul _ hN.ne']
    ext x i
    rw [fan_frame_aux_shear_apply _ _ (hne' s hs), hu, hdydef]
    simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  have hdyC : ContDiffOn ℝ ∞ (fun s ↦ Layer.shearCLM (T.xi l' s)) (Icc a₂ (T.t (k + 1))) := by
    have h := fan_kit_aux_dyad_smooth.comp_contDiffOn hτ
    exact h.congr fun s hs ↦ hdy s hs
  exact hsite.sub (hΩ.smul hdyC)

/-- A trigonometric identity for the difference of two fan rates. -/
theorem fan_kit_aux_trig_cancel (r d s Ω τk τl τq : ℝ) :
    (r + d * Real.sin (2 * τk) - s * Real.cos (2 * τk) + Ω * -(Real.sin (τq - τk) ^ 2)) -
      (r + d * Real.sin (2 * τl) - s * Real.cos (2 * τl) + Ω * -(Real.sin (τq - τl) ^ 2)) =
    Real.sin (τk - τl) * (2 * (d * Real.cos (τk + τl) + s * Real.sin (τk + τl)) +
      Ω * Real.sin (2 * τq - (τk + τl))) := by
  have e1 : Real.sin (2 * τk) - Real.sin (2 * τl) =
      2 * Real.cos (τk + τl) * Real.sin (τk - τl) := by
    rw [show 2 * τk = (τk + τl) + (τk - τl) by ring, show 2 * τl = (τk + τl) - (τk - τl) by ring]
    generalize τk + τl = u
    generalize τk - τl = v
    rw [Real.sin_add, Real.sin_sub]; ring
  have e2 : Real.cos (2 * τk) - Real.cos (2 * τl) =
      -2 * Real.sin (τk + τl) * Real.sin (τk - τl) := by
    rw [show 2 * τk = (τk + τl) + (τk - τl) by ring, show 2 * τl = (τk + τl) - (τk - τl) by ring]
    generalize τk + τl = u
    generalize τk - τl = v
    rw [Real.cos_add, Real.cos_sub]; ring
  have e3 : Real.sin (τq - τk) ^ 2 - Real.sin (τq - τl) ^ 2 =
      -(Real.sin (2 * τq - (τk + τl)) * Real.sin (τk - τl)) := by
    rw [show 2 * τq - (τk + τl) = (τq - τk) + (τq - τl) by ring, show τk - τl =
        (τq - τl) - (τq - τk) by ring]
    generalize τq - τk = A
    generalize τq - τl = B
    rw [Real.sin_add, Real.sin_sub]
    linear_combination (-(Real.sin A ^ 2)) * Real.sin_sq_add_cos_sq B +
        (Real.sin B ^ 2) * Real.sin_sq_add_cos_sq A
  linear_combination d * e1 - s * e2 - Ω * e3

/-- The base vorticity has derivative `κ A0 sin (tauTilt 0)` on every stage. -/
theorem fan_kit_aux_base_shear (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T)
    (k : ℕ) (hk : 1 ≤ k)
    (u : ℝ) (hu : u ∈ Ioo (T.t k) (T.t (k + 1))) :
    HasDerivAt (T.Omega 0) (κ * T.Agrad 0 u * Real.sin (T.tauTilt 0 u)) u := by
  have hSF := staircase_facts NStar Cg T hT
  obtain ⟨hc, hrun⟩ := hT.run k hk
  have hψc : ContinuousOn T.ψ (Icc 0 (T.t (k + 1))) := hrun.smooth.continuousOn
  have hu0 : 0 < u := by
    have := hSF.t_strictMono.monotone (Nat.zero_le k); rw [hSF.t_zero] at this; linarith [hu.1]
  have h := Evolution.Tower.run_solvesStage_aux_Om0 T (T.t (k + 1)) u hψc ⟨hu0, hu.2⟩
  have hfun : T.Omega 0 = T.Om0 := by funext s; simp [Tower.TowerData.Omega]
  rw [hfun]
  refine h.congr_deriv ?_
  obtain ⟨h1, -, hA, -⟩ := TowerEstimates.TowerData.RInputs.prelim_aux_base_data T u
  have hs : Real.sin (T.tauTilt 0 u) = Real.sin (T.ψ u) := by
    have := fan_ident_aux_sin (T.xiN 0 u)
    rw [h1, div_one] at this
    rw [Tower.TowerData.tauTilt, Tower.TowerData.zc, this]
    simp [Tower.TowerData.xiN, frameE2, e]
  rw [hA, hs]

/-- A weighted bound with an extra factor `ρ` turns into a bound with the weights `ρ W ≤ W'`. -/
theorem fan_kit_aux_toRate {F ρ : ℝ} {W W' : ℕ → ℝ} {n : ℕ} {f : ℝ → ℝ} {s : Set ℝ}
    (hF : Kit.Weight.Bdd (F * ρ) W n f s)
    (hF0 : 0 ≤ F) (hρ : ∀ i ≤ n, ρ * W i ≤ W' i) : Kit.Weight.Bdd F W' n f s := by
  intro m hm x hx
  calc |iteratedDerivWithin m f s x| ≤ F * ρ * W m := hF m hm x hx
    _ = F * (ρ * W m) := by ring
    _ ≤ F * W' m := mul_le_mul_of_nonneg_left (hρ m hm) hF0

/-- The base tilt has derivative the rotation rate `-⟨ξ̂, Dlt 0 ξ̂^⊥⟩`. -/
theorem fan_kit_aux_base_tilt (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T)
    (k : ℕ) (hk : 1 ≤ k)
    (u : ℝ) (hu : u ∈ Ioo (T.t k) (T.t (k + 1))) :
    HasDerivAt (T.tauTilt 0) (-inner ℝ (unitVec (T.xiN 0 u))
      ((T.Dlt 0 u) (perp (unitVec (T.xiN 0 u))))) u := by
  have hSF := staircase_facts NStar Cg T hT
  have hκ := hT.klog.1
  have hk1 : 1 ≤ k + 1 := by omega
  obtain ⟨hS, -⟩ := hT.state (k + 1) hk1
  have hSt := hT.state (k + 1) hk1
  obtain ⟨hc, hrun⟩ := hT.run k hk
  have huT : u < T.Tstar := lt_trans hu.2 (hSF.t_lt (k + 1))
  have hsum := Tower.chain_drive_man_budget_aux_psi0Sched_sum T (k + 1) hSt (k + 1) (by omega)
  have hψsmall : ∀ s ∈ Icc 0 (T.t (k + 1)), |T.ψ s| < 1 := by
    intro s hs
    have h := hS.S9_sup s hs
    have h2 : ∑ j ∈ Finset.Icc 1 (k + 1), 2 * T.psi0Sched j = 2 * ∑ j ∈ Finset.Icc 1 (k + 1),
        T.psi0Sched j := by
      rw [Finset.mul_sum]
    have h3 : ∑ j ∈ Finset.Icc 1 (k + 1), 2 * (T.steerSched j * T.frakA (j - 1) ^ (-(1 / 3 : ℝ))) =
        ∑ j ∈ Finset.Icc 1 (k + 1), 2 * T.psi0Sched j := by rfl
    rw [h3, h2] at h
    linarith
  have htk0 : 0 < T.t k := by
    have := hSF.t_strictMono (show 0 < k by omega); rwa [hSF.t_zero] at this
  have hu0 : 0 < u := by linarith [hu.1]
  have hev : T.tauTilt 0 =ᶠ[nhds u] T.ψ := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with s hs
    have hs0 : s ∈ Icc 0 (T.t (k + 1)) := ⟨by linarith [hs.1, htk0], hs.2.le⟩
    have hm := hψsmall s hs0
    exact Tower.chain_closed_aux_base_tilt T s ⟨by linarith [(abs_lt.1 hm).1, Real.pi_gt_three],
      by linarith [(abs_lt.1 hm).2, Real.pi_gt_three]⟩
  have hψd : HasDerivAt T.ψ (deriv T.ψ u) u := by
    have hd : DifferentiableOn ℝ T.ψ (Icc 0 (T.t (k + 1))) := hrun.smooth.differentiableOn (by simp)
    exact ((hd u ⟨hu0.le, hu.2.le⟩).differentiableAt (Icc_mem_nhds hu0 hu.2)).hasDerivAt
  refine (hψd.congr_of_eventuallyEq hev).congr_deriv ?_
  obtain ⟨-, -, -, -, hD, -⟩ := fan_ident NStar Cg T hT k hk u hu huT
  have hne0 : T.xiN 0 u ≠ 0 := by
    intro h; have h1 := (TowerEstimates.TowerData.RInputs.prelim_aux_base_data T u).1
    rw [h, norm_zero] at h1; exact zero_ne_one h1
  rw [hD 0 (by omega), fan_kit_aux_Jframe _ hne0, Finset.range_zero, Finset.sum_empty]
  ring

/-- The fan kit of a planar tower from its fan rows, for a site error field `E` with rows where `G`
holds. -/
theorem fan_kit_of_rows (NStar : ℝ → ℝ) (T : TowerData κ Pr) (hT : TowerSpecCore NStar T)
    (hSF : StaircaseFacts T)
    (E : ℕ → ℝ → R2 →L[ℝ] R2) (G : ℕ → ℕ → ℝ → Prop) (n : ℕ)
    (hold : ∀ k, 1 ≤ k → ∀ t' ∈ T.I k, ∀ m, 1 ≤ m → m ≤ k → T.IntervalL m (T.tIn m) t')
    (hxi : ∀ k, 1 ≤ k → ∀ l, 1 ≤ l → l ≤ k + 1 → ∀ y ∈ Icc (T.tIn l) (T.t (k + 1)), T.xiN l y ≠ 0)
    (hsiteD : ∀ k, 1 ≤ k → ∀ l', l' ≤ k → ∀ a₂, T.t l' ≤ a₂ →
      ContDiffOn ℝ ∞ (Reg.siteD T l') (Icc a₂ (T.t (k + 1))))
    (hEsm : ∀ k, 1 ≤ k → ∀ l', l' ≤ k → ∀ a₂ b₂, T.t k < a₂ → a₂ < b₂ → b₂ < T.t (k + 1) →
      ContDiffOn ℝ ∞ (E l') (Icc a₂ b₂))
    (hpos : ∀ l, 0 < T.psi0 (l + 1) ∧ 0 < T.varpiS l ∧ 0 < T.sigmaFlat l)
    (hU : ∃ C : ℝ, ∀ l k, l ≤ k → Kit.Weight.SubMult C (fun i ↦ T.Ufan l k i))
    (hcur_eq : ∀ l k i, l ≤ k → T.psi0 (l + 1) * T.Ufan l k i = ∑ m ∈ Finset.Icc l k,
      T.psi0 (m + 1) * T.varpiS m ^ i)
    (hterm : ∀ l k i, l ≤ k → ∀ m ∈ Finset.Icc l k, T.psi0 (m + 1) * T.varpiS m ^ i ≤
      T.psi0 (l + 1) * T.Ufan l k i)
    (htilt : ∃ C : ℝ, ∀ i ≤ n, ∀ k, 1 ≤ k → ∀ l, l ≤ k →
      ∀ t' ∈ Ico (T.t k) (T.t (k + 1)), t' < T.Tstar →
      |iteratedDerivWithin i (T.tauTilt l) (Ici 0) t'| ≤ C * ∑ m ∈ Finset.Icc l k,
          T.psi0 (m + 1) * T.varpiS m ^ i)
    (hshear : ∃ C : ℝ, ∀ i ≤ n, ∀ k, 1 ≤ k → ∀ l, l ≤ k →
          ∀ t' ∈ Ico (T.t k) (T.t (k + 1)), t' < T.Tstar →
      |iteratedDerivWithin i (T.Omega l) (Ici 0) t'| ≤ C * T.sigmaFlat l * T.Ufan l k i)
    (hlogA : ∃ C : ℝ, ∀ i, 1 ≤ i → i ≤ n → ∀ k, 1 ≤ k → ∀ l, l ≤ k →
          ∀ t' ∈ Ico (T.t k) (T.t (k + 1)), t' < T.Tstar →
      |iteratedDerivWithin i (fun x ↦ Real.log (T.Agrad l x)) (Ici 0) t'| ≤ C * T.Ufan l k i)
    (herr : ∃ C : ℝ, ∀ i ≤ n, ∀ k, 1 ≤ k → ∀ l', 1 ≤ l' → l' ≤ k →
          ∀ t' ∈ Ico (T.t k) (T.t (k + 1)), t' < T.Tstar →
      G k l' t' → ‖iteratedDerivWithin i (E l') (Ici 0) t'‖ ≤
          C * T.psi0 (l' + 1) * T.varpiS l' * T.Ufan l' k i)
    (hsmooth : ∀ k, 1 ≤ k → ∃ a < T.t k, (∀ l, l ≤ k →
      ContDiffOn ℝ ∞ (T.tauTilt l) (Icc a (T.t (k + 1))) ∧
          ContDiffOn ℝ ∞ (T.Omega l) (Icc a (T.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (T.Agrad l) (Icc a (T.t (k + 1))) ∧
          ContDiffOn ℝ ∞ (fun x ↦ ‖T.xiN l x‖) (Icc a (T.t (k + 1)))) ∧
    ContDiffOn ℝ ∞ (T.Strue k) (Icc a (T.t (k + 1)))) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.t k < a' → a' < b' →
          b' < T.t (k + 1) →
      (∀ l', l' ≤ k + 1 → ∀ y ∈ Icc a' b', T.xiN l' y ≠ 0) ∧
      (∀ l', l' ≤ k → ContDiffOn ℝ ∞ (T.tauTilt l') (Icc a' b') ∧
          ContDiffOn ℝ ∞ (T.Omega l') (Icc a' b') ∧
        ContDiffOn ℝ ∞ (T.Agrad l') (Icc a' b') ∧ ContDiffOn ℝ ∞ (Reg.siteD T l') (Icc a' b') ∧
        ContDiffOn ℝ ∞ (E l') (Icc a' b')) ∧
      Kit.Weight.SubMult M (fun i ↦ T.Ufan lam k i) ∧ 1 ≤ T.Ufan lam k 0 ∧
      (∀ l', l' ≤ lam → Kit.Weight.Bdd (M * T.psi0 (l' + 1)) (fun i ↦ T.Ufan lam k i) n
          (T.tauTilt l') (Icc a' b')) ∧
      (∀ l', lam ≤ l' → l' ≤ k →
        Kit.Weight.Bdd (M * T.psi0 (lam + 1)) (fun i ↦ T.Ufan lam k i) n
          (T.tauTilt l') (Icc a' b')) ∧
      (∀ l', l' ≤ lam → Kit.Weight.Bdd (M * T.sigmaFlat l') (fun i ↦ T.Ufan lam k i) n
          (T.Omega l') (Icc a' b')) ∧
      (∀ l', 1 ≤ l' → l' ≤ lam → l' ≤ k → (∀ y ∈ Icc a' b', G k l' y) → ∀ i j : Fin 2,
        Kit.Weight.Bdd (M * T.psi0 (l' + 1) * T.varpiS l') (fun i ↦ T.Ufan lam k i) n
          (fun s ↦ inner ℝ (e i) ((E l' s) (e j))) (Icc a' b')) ∧
      (∀ l', l' ≤ lam → ∀ m, m + 1 ≤ n → ∀ y ∈ Icc a' b',
        |iteratedDerivWithin m (derivWithin (fun x ↦ Real.log (T.Agrad l' x)) (Icc a' b'))
            (Icc a' b') y| ≤
          M * T.Ufan lam k (m + 1)) := by
  obtain ⟨CU, hU⟩ := hU
  obtain ⟨C1, h1⟩ := htilt
  obtain ⟨C2, h2⟩ := hshear
  obtain ⟨C3, h3⟩ := hlogA
  obtain ⟨C5, h5⟩ := herr
  obtain ⟨CM, hM⟩ := (fan_sched NStar T hT).U_mono
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = 1 + |C1| + |C2| + |C3| + |C5| + |CM| + |CU| := ⟨_, rfl⟩
  have ha1 := abs_nonneg C1
  have ha2 := abs_nonneg C2
  have ha3 := abs_nonneg C3
  have ha5 := abs_nonneg C5
  have haM := abs_nonneg CM
  have haU := abs_nonneg CU
  have hM0 : 0 ≤ M := by linarith
  have hC1M : |C1| ≤ M := by rw [hMdef]; linarith
  have hC2M : |C2| ≤ M := by rw [hMdef]; linarith
  have hC3M : |C3| ≤ M := by rw [hMdef]; linarith
  have hC5M : |C5| ≤ M := by rw [hMdef]; linarith
  have hCMM : |CM| ≤ M := by rw [hMdef]; linarith
  have hCUM : CU ≤ M := by rw [hMdef]; linarith [le_abs_self CU]
  refine ⟨M ^ 2, by nlinarith, ?_⟩
  intro k hk lam hlam a' b' hka hab hbk
  have hψ : ∀ m, 0 < T.psi0 (m + 1) := fun m ↦ (hpos m).1
  have hϖ : ∀ m, 0 < T.varpiS m := fun m ↦ (hpos m).2.1
  have hσp : ∀ m, 0 < T.sigmaFlat m := fun m ↦ (hpos m).2.2
  have hUK : Kit.Weight.SubMult CU (fun i ↦ T.Ufan lam k i) := hU lam k hlam
  have hUKM : Kit.Weight.SubMult (M ^ 2) (fun i ↦ T.Ufan lam k i) :=
    ⟨hUK.pos, fun m n ↦ (hUK.mul_le m n).trans
      (mul_le_mul_of_nonneg_right (by nlinarith) (hUK.pos _).le)⟩
  have hU0 : 1 ≤ T.Ufan lam k 0 := by
    have h := hterm lam k 0 hlam lam (Finset.mem_Icc.2 ⟨le_rfl, hlam⟩)
    rw [pow_zero, mul_one] at h
    exact le_of_mul_le_mul_left (by linarith) (hψ lam)
  have hmono : ∀ l', l' ≤ lam → ∀ i, T.Ufan l' k i ≤ M * T.Ufan lam k i := by
    intro l' hl' i
    calc T.Ufan l' k i ≤ CM * T.Ufan lam k i := hM l' lam k i hl' hlam
      _ ≤ |CM| * T.Ufan lam k i := mul_le_mul_of_nonneg_right (le_abs_self _) (hUK.pos i).le
      _ ≤ M * T.Ufan lam k i := mul_le_mul_of_nonneg_right hCMM (hUK.pos i).le
  have hcurmono : ∀ l', lam ≤ l' → l' ≤ k → ∀ i, T.psi0 (l' + 1) * T.Ufan l' k i ≤
      T.psi0 (lam + 1) * T.Ufan lam k i := by
    intro l' h1' h2' i
    rw [hcur_eq l' k i h2', hcur_eq lam k i hlam]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc h1' le_rfl)
    intro m _ _; exact mul_nonneg (hψ m).le (pow_nonneg (hϖ m).le _)
  have htk1 : T.t (k + 1) < T.Tstar := hSF.t_lt (k + 1)
  have htk0 : 0 < T.t k := by
    have := hSF.t_strictMono (show 0 < k by omega); rwa [hSF.t_zero] at this
  have hJ : ∀ y ∈ Icc a' b', y ∈ Ioo (T.t k) (T.t (k + 1)) ∧ y < T.Tstar ∧
      y ∈ Ico (T.t k) (T.t (k + 1)) :=
    fun y hy ↦ ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, by linarith [hy.2],
      ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  obtain ⟨a₂, ha₂⟩ : ∃ a₂ : ℝ, a₂ = (T.t k + a') / 2 := ⟨_, rfl⟩
  have ha₂k : T.t k < a₂ := by rw [ha₂]; linarith
  have ha₂a : a₂ < a' := by rw [ha₂]; linarith
  have ha₂0 : 0 ≤ a₂ := by linarith
  obtain ⟨b₂, hb₂⟩ : ∃ b₂ : ℝ, b₂ = (b' + T.t (k + 1)) / 2 := ⟨_, rfl⟩
  have hb₂b : b' < b₂ := by rw [hb₂]; linarith
  have hb₂k : b₂ < T.t (k + 1) := by rw [hb₂]; linarith
  obtain ⟨a₀, ha₀, hsm, -⟩ := hsmooth k hk
  have hsub₂ : Icc a₂ (T.t (k + 1)) ⊆ Icc a₀ (T.t (k + 1)) := Icc_subset_Icc (by linarith) le_rfl
  have hsubJ : Icc a' b' ⊆ Icc a₂ (T.t (k + 1)) := Icc_subset_Icc ha₂a.le hbk.le
  have hsubJ' : Icc a' b' ⊆ Icc a₂ b₂ := Icc_subset_Icc ha₂a.le hb₂b.le
  have hUJ := uniqueDiffOn_Icc hab
  have hτC₂ : ∀ l', l' ≤ k → ContDiffOn ℝ ∞ (T.tauTilt l') (Icc a₂ (T.t (k + 1))) :=
    fun l' hl' ↦ (hsm l' hl').1.mono hsub₂
  have hΩC₂ : ∀ l', l' ≤ k → ContDiffOn ℝ ∞ (T.Omega l') (Icc a₂ (T.t (k + 1))) :=
    fun l' hl' ↦ (hsm l' hl').2.1.mono hsub₂
  have hAC₂ : ∀ l', l' ≤ k → ContDiffOn ℝ ∞ (T.Agrad l') (Icc a₂ (T.t (k + 1))) :=
    fun l' hl' ↦ (hsm l' hl').2.2.1.mono hsub₂
  have hEC₂ : ∀ l', l' ≤ k → ContDiffOn ℝ ∞ (E l') (Icc a₂ b₂) :=
    fun l' hl' ↦ hEsm k hk l' hl' a₂ b₂ ha₂k (by linarith) hb₂k
  have hSC₂ : ∀ l', l' ≤ k → ContDiffOn ℝ ∞ (Reg.siteD T l') (Icc a₂ (T.t (k + 1))) := fun l' hl' ↦
    hsiteD k hk l' hl' a₂ ((hSF.t_strictMono.monotone hl').trans ha₂k.le)
  have hne : ∀ l', l' ≤ k + 1 → ∀ y ∈ Icc a' b', T.xiN l' y ≠ 0 := by
    intro l' hl' y hy
    rcases Nat.eq_zero_or_pos l' with h0 | hpos'
    · subst h0; intro h; have h1' := (TowerEstimates.TowerData.RInputs.prelim_aux_base_data T y).1
      rw [h, norm_zero] at h1'; exact zero_ne_one h1'
    · exact hxi k hk l' hpos' hl' y
        ⟨(hSF.t_strictMono.monotone (show l' - 1 ≤ k by omega)).trans
          (hJ y hy).2.2.1, (hJ y hy).1.2.le⟩
  have hApos : ∀ l', l' ≤ k → ∀ y ∈ Icc a₂ (T.t (k + 1)), 0 < T.Agrad l' y := by
    intro l' hl' y hy
    have hyI : y ∈ T.I k := ⟨by linarith [hy.1], hy.2⟩
    rcases Nat.eq_zero_or_pos l' with hl0 | hl1
    · subst hl0
      rw [(TowerEstimates.TowerData.RInputs.prelim_aux_base_data T y).2.2.1]; exact lt_of_lt_of_le
          (by norm_num) T.base.A0_ge
    · have := (hold k hk y hyI l' hl1 hl').A_window y
        ⟨(hSF.t_strictMono.monotone (show l' - 1 ≤ k by omega)).trans (by linarith [hy.1]), le_rfl⟩
        ((hSF.t_strictMono.monotone hl').trans (by linarith [hy.1]))
      linarith [hSF.A_pos l', this.1]
  have hlogC₂ : ∀ l', l' ≤ k →
      ContDiffOn ℝ ∞ (fun x ↦ Real.log (T.Agrad l' x)) (Icc a₂ (T.t (k + 1))) :=
    fun l' hl' ↦ (hAC₂ l' hl').log fun y hy ↦ (hApos l' hl' y hy).ne'
  refine ⟨hne, fun l' hl' ↦
      ⟨(hτC₂ l' hl').mono hsubJ, (hΩC₂ l' hl').mono hsubJ, (hAC₂ l' hl').mono hsubJ,
    (hSC₂ l' hl').mono hsubJ, (hEC₂ l' hl').mono hsubJ'⟩, hUKM, hU0, ?_, ?_, ?_, ?_, ?_⟩
  · intro l' hl'
    refine fan_kit_aux_read (hτC₂ l' (by omega)) ha₂0 ha₂a hab hbk fun i hi y hy ↦ ?_
    have h := h1 i hi k hk l' (by omega) y (hJ y hy).2.2 (hJ y hy).2.1
    rw [← hcur_eq l' k i (by omega)] at h
    have hUi := (hU l' k (by omega)).pos i
    calc |iteratedDerivWithin i (T.tauTilt l') (Ici 0) y| ≤
          C1 * (T.psi0 (l' + 1) * T.Ufan l' k i) := h
      _ ≤ |C1| * (T.psi0 (l' + 1) * T.Ufan l' k i) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg (hψ l').le hUi.le)
      _ ≤ M * (T.psi0 (l' + 1) * (M * T.Ufan lam k i)) :=
          mul_le_mul hC1M (mul_le_mul_of_nonneg_left (hmono l' hl' i) (hψ l').le)
            (mul_nonneg (hψ l').le hUi.le) hM0
      _ = M ^ 2 * T.psi0 (l' + 1) * T.Ufan lam k i := by ring
  · intro l' h1' h2'
    refine fan_kit_aux_read (hτC₂ l' h2') ha₂0 ha₂a hab hbk fun i hi y hy ↦ ?_
    have h := h1 i hi k hk l' h2' y (hJ y hy).2.2 (hJ y hy).2.1
    rw [← hcur_eq l' k i h2'] at h
    have hUi := (hU l' k h2').pos i
    calc |iteratedDerivWithin i (T.tauTilt l') (Ici 0) y| ≤
          C1 * (T.psi0 (l' + 1) * T.Ufan l' k i) := h
      _ ≤ |C1| * (T.psi0 (l' + 1) * T.Ufan l' k i) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg (hψ l').le hUi.le)
      _ ≤ M * (T.psi0 (lam + 1) * T.Ufan lam k i) :=
        mul_le_mul hC1M (hcurmono l' h1' h2' i) (mul_nonneg (hψ l').le hUi.le) hM0
      _ ≤ M ^ 2 * (T.psi0 (lam + 1) * T.Ufan lam k i) :=
          mul_le_mul_of_nonneg_right (by nlinarith) (mul_nonneg (hψ lam).le (hUK.pos i).le)
      _ = M ^ 2 * T.psi0 (lam + 1) * T.Ufan lam k i := by ring
  · intro l' hl'
    refine fan_kit_aux_read (hΩC₂ l' (by omega)) ha₂0 ha₂a hab hbk fun i hi y hy ↦ ?_
    have h := h2 i hi k hk l' (by omega) y (hJ y hy).2.2 (hJ y hy).2.1
    have hUi := (hU l' k (by omega)).pos i
    calc |iteratedDerivWithin i (T.Omega l') (Ici 0) y| ≤ C2 * T.sigmaFlat l' * T.Ufan l' k i := h
      _ ≤ |C2| * T.sigmaFlat l' * T.Ufan l' k i :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (hσp l').le) hUi.le
      _ ≤ M * T.sigmaFlat l' * (M * T.Ufan lam k i) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hC2M (hσp l').le) (hmono l' hl' i) hUi.le
            (mul_nonneg hM0 (hσp l').le)
      _ = M ^ 2 * T.sigmaFlat l' * T.Ufan lam k i := by ring
  · intro l' hpos hl' hl'k hG i j m hm y hy
    have hEsm := hEC₂ l' hl'k
    have hrow := fan_kit_aux_readE hEsm ha₂0 ha₂a hab hb₂b
      (B := fun i ↦ C5 * T.psi0 (l' + 1) * T.varpiS l' * T.Ufan l' k i) (n := n)
      (fun i hi y hy ↦ h5 i hi k hk l' hpos hl'k y (hJ y hy).2.2 (hJ y hy).2.1 (hG y hy))
    have hUm := (hU l' k hl'k).pos m
    calc |iteratedDerivWithin m (fun s ↦ inner ℝ (e i) ((E l' s) (e j))) (Icc a' b') y|
        ≤ ‖iteratedDerivWithin m (E l') (Icc a' b') y‖ :=
          fan_kit_aux_entry hUJ hy (((hEsm.mono hsubJ').contDiffWithinAt hy).of_le
            (by norm_cast; exact le_top)) i j
      _ ≤ C5 * T.psi0 (l' + 1) * T.varpiS l' * T.Ufan l' k m := hrow m hm y hy
      _ ≤ |C5| * T.psi0 (l' + 1) * T.varpiS l' * T.Ufan l' k m := by
          apply mul_le_mul_of_nonneg_right _ hUm.le
          exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_abs_self _) (hψ l').le) (hϖ l').le
      _ ≤ M * T.psi0 (l' + 1) * T.varpiS l' * (M * T.Ufan lam k m) := by
          apply mul_le_mul _ (hmono l' hl' m) hUm.le
              (mul_nonneg (mul_nonneg hM0 (hψ l').le) (hϖ l').le)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC5M (hψ l').le) (hϖ l').le
      _ = M ^ 2 * T.psi0 (l' + 1) * T.varpiS l' * T.Ufan lam k m := by ring
  · intro l' hl' m hm y hy
    have heq : iteratedDerivWithin m (derivWithin (fun x ↦ Real.log (T.Agrad l' x)) (Icc a' b'))
        (Icc a' b') y =
        iteratedDerivWithin (m + 1) (fun x ↦ Real.log (T.Agrad l' x)) (Icc a' b') y := by
      rw [iteratedDerivWithin_succ']
    rw [heq, iteratedDerivWithin_Icc_subset hab ha₂a.le hbk.le (hlogC₂ l' (by omega)) hy]
    have hev : Icc a₂ (T.t (k + 1)) =ᶠ[nhds y] Ici 0 := by
      have h1' : Ioo a₂ (T.t (k + 1)) ∈ nhds y :=
        Ioo_mem_nhds (by linarith [hy.1]) (by linarith [hy.2])
      filter_upwards [h1'] with z hz
      simp only [eq_iff_iff]
      exact ⟨fun _ ↦ (by linarith [hz.1] : (0 : ℝ) ≤ z), fun _ ↦ ⟨hz.1.le, hz.2.le⟩⟩
    rw [iteratedDerivWithin_congr_set hev]
    have := h3 (m + 1) (by omega) (by omega) k hk l' (by omega) y (hJ y hy).2.2 (hJ y hy).2.1
    have hUm := (hU l' k (by omega)).pos (m + 1)
    calc |iteratedDerivWithin (m + 1) (fun x ↦ Real.log (T.Agrad l' x)) (Ici 0) y| ≤
          C3 * T.Ufan l' k (m + 1) := this
      _ ≤ |C3| * T.Ufan l' k (m + 1) := mul_le_mul_of_nonneg_right (le_abs_self _) hUm.le
      _ ≤ M * (M * T.Ufan lam k (m + 1)) := mul_le_mul hC3M (hmono l' hl' _) hUm.le hM0
      _ = M ^ 2 * T.Ufan lam k (m + 1) := by ring

/-- The fan kit: from the fan bounds of order `a`, weighted bounds on the time derivatives of the
tilts, shears, site gradient errors and log gradient sizes of the layers on every subinterval of a
stage, in units of the fan sums `Ufan`. -/
theorem fan_kit (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (a : ℕ) (hfan : FanBounds T a)
    (hcur : ((∀ l l', l ≤ l' → T.psi0 (l' + 1) ≤ T.psi0 (l + 1)) ∧
    (∀ l l', l ≤ l' → T.varpiS l ≤ T.varpiS l') ∧
    (∀ l, 0 < T.psi0 (l + 1) ∧ 0 < T.varpiS l ∧ 0 < T.sigmaFlat l) ∧
    (∃ C : ℝ, ∀ l, T.sigmaFlat l * T.psi0 (l + 1) ≤ C * T.varpiS l ∧
      T.varpiS l ≤ C * (T.sigmaFlat l * T.psi0 (l + 1))) ∧
    (∀ l, Kit.Weight.SubMult 1 (fun i ↦ T.varpiS l ^ i)) ∧
    (∃ C : ℝ, ∀ l k, l ≤ k → Kit.Weight.SubMult C (fun i ↦ T.Ufan l k i)) ∧
    (∀ l k i, l ≤ k → T.psi0 (l + 1) * T.Ufan l k i = ∑ m ∈ Finset.Icc l k,
      T.psi0 (m + 1) * T.varpiS m ^ i) ∧
    (∀ l k i, l ≤ k → ∀ m ∈ Finset.Icc l k, T.psi0 (m + 1) * T.varpiS m ^ i ≤
      T.psi0 (l + 1) * T.Ufan l k i) ∧
    (∀ l' l k i, l' ≤ l → l ≤ k → T.varpiS l' * T.Ufan l k i ≤ T.Ufan l k (i + 1)) ∧
    (∃ C : ℝ, ∀ i l, 1 ≤ l → ∑ l' ∈ Finset.range l, T.varpiS l' ^ (i + 1) ≤
      C * T.varpiS (l - 1) ^ (i + 1)) ∧
    (∀ a, ∃ C : ℝ, ∀ l k, l ≤ k → T.Ufan l k a ≤ C * T.varpiS l ^ a) ∧
    (∀ i, ∃ C : ℝ, ∀ k, ∑ l' ∈ Finset.range k,
      T.varpiS l' * (T.psi0 (l' + 1) * T.Ufan l' k i) ≤ C))) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.t k < a' → a' < b' →
    b' < T.t (k + 1) →
      (∀ l', l' ≤ k + 1 → ∀ y ∈ Icc a' b', T.xiN l' y ≠ 0) ∧
      (∀ l', l' ≤ k → ContDiffOn ℝ ∞ (T.tauTilt l') (Icc a' b') ∧
        ContDiffOn ℝ ∞ (T.Omega l') (Icc a' b') ∧
        ContDiffOn ℝ ∞ (T.Agrad l') (Icc a' b') ∧ ContDiffOn ℝ ∞ (Reg.siteD T l') (Icc a' b') ∧
        ContDiffOn ℝ ∞ (fun s ↦ Reg.siteD T l' s - T.Omega l' s • Layer.shearCLM (T.xi l' s))
          (Icc a' b')) ∧
      Kit.Weight.SubMult M (fun i ↦ T.Ufan lam k i) ∧ 1 ≤ T.Ufan lam k 0 ∧
      (∀ l', l' ≤ lam → Kit.Weight.Bdd (M * T.psi0 (l' + 1)) (fun i ↦ T.Ufan lam k i) a
        (T.tauTilt l') (Icc a' b')) ∧
      (∀ l', lam ≤ l' → l' ≤ k →
        Kit.Weight.Bdd (M * T.psi0 (lam + 1)) (fun i ↦ T.Ufan lam k i) a
          (T.tauTilt l') (Icc a' b')) ∧
      (∀ l', l' ≤ lam → Kit.Weight.Bdd (M * T.sigmaFlat l') (fun i ↦ T.Ufan lam k i) a
        (T.Omega l') (Icc a' b')) ∧
      (∀ l', l' ≤ lam → l' < k → ∀ i j : Fin 2,
        Kit.Weight.Bdd (M * T.psi0 (l' + 1) * T.varpiS l') (fun i ↦ T.Ufan lam k i) a
          (fun s ↦
            inner ℝ (e i) ((Reg.siteD T l' s - T.Omega l' s • Layer.shearCLM (T.xi l' s)) (e j)))
            (Icc a' b')) ∧
      (∀ l', l' ≤ lam → ∀ m, m + 1 ≤ a → ∀ y ∈ Icc a' b',
        |iteratedDerivWithin m (derivWithin (fun x ↦ Real.log (T.Agrad l' x)) (Icc a' b'))
            (Icc a' b') y| ≤
          M * T.Ufan lam k (m + 1)) := by
  have hSF := staircase_facts NStar Cg T hT
  obtain ⟨-, -, hpos, -, -, hU, hcur_eq, hterm, -⟩ := hcur
  obtain ⟨M, hM1, hM⟩ := fan_kit_of_rows NStar T hT.toCore hSF
    (fun l' s ↦ Reg.siteD T l' s - T.Omega l' s • Layer.shearCLM (T.xi l' s))
      (fun k l' _ ↦ l' < k) a
    (fun k hk t' ht m h1 h2 ↦ (hT.older k hk t' ht m h1 h2).1) (fan_kit_aux_xi_ne NStar Cg T hT)
    (fun k _ ↦ fan_kit_aux_siteD_smooth NStar Cg hNuni T hT k)
    (fun k hk l' hl' a₂ b₂ ha _ hb ↦ by
      obtain ⟨a₀, ha₀, hsm, -⟩ := hfan.smooth k hk
      have hsub : Icc a₂ (T.t (k + 1)) ⊆ Icc a₀ (T.t (k + 1)) := Icc_subset_Icc (by linarith) le_rfl
      exact (fan_kit_aux_err_smooth NStar Cg hNuni T hT k hk l' hl' a₂
          ((hSF.t_strictMono.monotone hl').trans ha.le)
        ((hsm l' hl').1.mono hsub) ((hsm l' hl').2.1.mono hsub)).mono (Icc_subset_Icc le_rfl hb.le))
    hpos hU hcur_eq hterm hfan.tilt hfan.shear hfan.logA
    (let ⟨C, h⟩ := hfan.err; ⟨C, fun i hi k hk l' h1 _ t' ht hT' hG ↦
          (h i hi k hk l' h1 hG t' ht hT').1⟩) hfan.smooth
  refine ⟨M, hM1, fun k hk lam hlam a' b' hka hab hbk ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hM k hk lam hlam a' b' hka hab hbk
  refine ⟨h1, h2, h3, h4, h5, h6, h7, fun l' hl' hl'k i j ↦ ?_, h9⟩
  rcases Nat.eq_zero_or_pos l' with rfl | hl'1
  · have htk0 : 0 < T.t k := by
      have := hSF.t_strictMono (show 0 < k by omega); rwa [hSF.t_zero] at this
    intro m _ y hy
    have hz : Set.EqOn (fun s ↦
        inner ℝ (e i) ((Reg.siteD T 0 s - T.Omega 0 s • Layer.shearCLM (T.xi 0 s)) (e j)))
        (fun _ ↦ (0 : ℝ)) (Icc a' b') := fun s hs ↦ by
      simp only [fan_kit_aux_err_base NStar Cg T hT s (by linarith [hs.1]),
          zero_apply, inner_zero_right]
    rw [iteratedDerivWithin_congr hz hy]
    have h0 : iteratedDerivWithin m (fun _ : ℝ ↦ (0 : ℝ)) (Icc a' b') y = 0 := by norm_num
    rw [h0, abs_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (hpos 0).1.le) (hpos 0).2.1.le)
        (h3.pos m).le
  · exact h8 l' hl'1 hl' hl'k.le (fun _ _ ↦ hl'k) i j

/-- The site temperature gradient of layer `l'` is the difference of the background temperature
gradients of layers `l' + 1` and `l'`. -/
theorem fan_read1_aux_siteG_eq (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T) (k : ℕ)
    (l' : ℕ) :
    ∀ s ∈ Icc (T.t l') (T.t (k + 1)),
      Reg.siteG T l' s = (T.bg (l' + 1) (T.t (k + 1))).G s - (T.bg l' (T.t (k + 1))).G s := by
  intro s hs
  have hSF := staircase_facts NStar Cg T hT
  obtain ⟨Cε, -, hjets⟩ := hT.jets
  have hsT : s < T.Tstar := lt_of_le_of_lt hs.2 (hSF.t_lt (k + 1))
  have ht_le : ∀ i, i ≤ l' → T.t i ≤ s := fun i hi ↦ (hSF.t_strictMono.monotone hi).trans hs.1
  have hdθ : ∀ i ∈ Finset.range (l' + 1), DifferentiableAt ℝ (T.θL i s) 0 := fun i hi ↦
    (hjets i s (ht_le i (by have := Finset.mem_range.1 hi; omega)) hsT).diffθ
  have hdθ' : ∀ i ∈ Finset.range l', DifferentiableAt ℝ (T.θL i s) 0 := fun i hi ↦
    hdθ i (Finset.mem_range.2 (by have := Finset.mem_range.1 hi; omega))
  have hTh : ∀ m, (T.bg m (T.t (k + 1))).Th s = fun x ↦ ∑ i ∈ Finset.range m, T.θL i s x := by
    intro m; funext x; simp [Tower.TowerData.bg, Tower.TowerData.Thlt, min_eq_left hs.2]
  have hpd : ∀ (m : ℕ) (j : Fin 2), (∀ i ∈ Finset.range m, DifferentiableAt ℝ (T.θL i s) 0) →
      pd j ((T.bg m (T.t (k + 1))).Th s) 0 = ∑ i ∈ Finset.range m, pd j (T.θL i s) 0 := by
    intro m j hd
    unfold pd
    rw [hTh m, fderiv_fun_sum hd, sum_apply]
  simp only [Background.G, Reg.siteG, Layer.siteGrad]
  rw [hpd (l' + 1) 0 hdθ, hpd (l' + 1) 1 hdθ, hpd l' 0 hdθ', hpd l' 1 hdθ',
    Finset.sum_range_succ, Finset.sum_range_succ]
  simp only [add_smul]
  abel

/-- The site temperature gradient of a built layer is smooth in time. -/
private theorem fan_read1_aux_siteG_smooth (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (k l' : ℕ) (hl'k : l' ≤ k) (a₂ : ℝ)
    (ha₂k : T.t l' ≤ a₂) :
    ContDiffOn ℝ ∞ (Reg.siteG T l') (Icc a₂ (T.t (k + 1))) := by
  have hSF := staircase_facts NStar Cg T hT
  have hIk : T.t (k + 1) ∈ T.I (k + 1) := ⟨le_rfl, (hSF.t_strictMono (Nat.lt_succ_self _)).le⟩
  have hG1 := (bg_coeff_smooth NStar Cg hNuni T hT (l' + 1) (k + 1) (by omega) (T.t (k + 1)) hIk).2
  have hG0 := (bg_coeff_smooth NStar Cg hNuni T hT l' (k + 1) (by omega) (T.t (k + 1)) hIk).2
  have hin1 : Icc a₂ (T.t (k + 1)) ⊆ Icc (T.tIn (l' + 1)) (T.t (k + 1)) :=
    Icc_subset_Icc
      (by rw [show T.tIn (l' + 1) = T.t (l' + 1 - 1) from rfl,
           show l' + 1 - 1 = l' by omega]; exact ha₂k) le_rfl
  have hin0 : Icc a₂ (T.t (k + 1)) ⊆ Icc (T.tIn l') (T.t (k + 1)) :=
    Icc_subset_Icc ((hSF.t_strictMono.monotone (show l' - 1 ≤ l' by omega)).trans ha₂k) le_rfl
  have hsub : Icc a₂ (T.t (k + 1)) ⊆ Icc (T.t l') (T.t (k + 1)) := Icc_subset_Icc ha₂k le_rfl
  refine ((hG1.mono hin1).sub (hG0.mono hin0)).congr fun s hs ↦ ?_
  exact fan_read1_aux_siteG_eq NStar Cg T hT k l' s (hsub hs)

/-- `Theta ≤ 0` and `Theta xi = -Agrad ξ̂` for a built layer after parking. -/
theorem fan_read1_aux_theta_xi (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T)
    (k : ℕ) (l' : ℕ) (hl'1 : 1 ≤ l') (hl'k : l' ≤ k) (y : ℝ)
    (hy : y ∈ Icc (T.t l') (T.t (k + 1))) :
    T.Theta l' y ≤ 0 ∧ T.Theta l' y • T.xi l' y = -(T.Agrad l' y) • unitVec (T.xiN l' y) := by
  have hSF := staircase_facts NStar Cg T hT
  have hk1 : 1 ≤ k + 1 := by omega
  have hIk1 : T.t (k + 1) ∈ T.I (k + 1) := ⟨le_rfl, (hSF.t_strictMono (Nat.lt_succ_self _)).le⟩
  obtain ⟨-, -, ⟨R, hKin, hAmp, K, _, -, -⟩, -⟩ :=
    hT.older (k + 1) hk1 (T.t (k + 1)) hIk1 l' hl'1 (by omega)
  have hred := (hT.state (k + 1) hk1).1
  have hramp : T.tIn l' + (T.N (l' - 1))⁻¹ ≤ T.t l' := hred.ramp_end l' hl'1 (by omega)
  have hN : 0 < T.N (l' - 1) := TowerEstimates.TowerData.amp_ode_aux_N_pos T (l' - 1)
  have hw1 : T.ramp l' y = 1 :=
    (Layer.ramp_flat Pr (T.bg l' (T.t (k + 1))) (T.N (l' - 1)) hN y).2
      (show T.tIn l' + (T.N (l' - 1))⁻¹ ≤ y by linarith [hy.1])
  have htIn : T.tIn l' ≤ T.t l' := hSF.t_strictMono.monotone (show l' - 1 ≤ l' by omega)
  have hyera : y ∈ Icc (T.tIn l') (T.t (k + 1)) := ⟨htIn.trans hy.1, hy.2⟩
  have htin : T.tIn l' ∈ Icc (T.tIn l') (T.t (k + 1)) := ⟨le_rfl, hyera.1.trans hyera.2⟩
  have hg0 : 0 ≤ T.growth l' y := by
    have h := (hAmp y hyera).1
    have heq : R.growth y = T.growth l' y := by
      change R.Rhat y (T.tIn l') (e 0) 0 = T.Rhat l' y (T.tIn l') (e 0) 0
      rw [hKin.Rhat_eq _ htin _ hyera]
    rwa [heq] at h
  have hΘle : T.Theta l' y ≤ 0 := by
    have hθs : 0 < (T.P l').thetaSeed := Real.rpow_pos_of_pos (Real.exp_pos _) _
    have : T.Theta l' y = -((T.P l').thetaSeed * T.growth l' y) := by
      unfold Tower.TowerData.Theta Tower.TowerData.sgnAmp; rw [ite_eq_right (by omega), hw1]; ring
    rw [this]; nlinarith [mul_nonneg hθs.le hg0]
  refine ⟨hΘle, ?_⟩
  -- At a zero of `xiN`, both sides vanish: `xi = N • xiN` and `unitVec 0 = 0`.
  by_cases hne : T.xiN l' y = 0
  · rw [show T.xi l' y = T.N l' • T.xiN l' y from rfl, hne]
    simp [unitVec]
  have hNl : 0 < T.N l' := TowerEstimates.TowerData.amp_ode_aux_N_pos T l'
  have hnorm : ‖T.xi l' y‖ = T.N l' * ‖T.xiN l' y‖ := by
    change ‖T.N l' • T.xiN l' y‖ = _; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hNl]
  have hnn : ‖T.xiN l' y‖ ≠ 0 := norm_ne_zero_iff.2 hne
  unfold Tower.TowerData.Agrad
  rw [hnorm, abs_of_nonpos hΘle, show T.xi l' y = T.N l' • T.xiN l' y from rfl, unitVec,
      smul_smul, smul_smul]
  congr 1
  field_simp

/-- The deviation of a layer's site temperature gradient from `Theta xi` is smooth in time. -/
theorem fan_read1_aux_errG_smooth (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (k : ℕ) (hk : 1 ≤ k) (l' : ℕ) (hl'1 : 1 ≤ l')
    (hl'k : l' ≤ k)
    (a₂ : ℝ) (ha₂k : T.t l' ≤ a₂)
    (hτ : ContDiffOn ℝ ∞ (T.tauTilt l') (Icc a₂ (T.t (k + 1))))
    (hA : ContDiffOn ℝ ∞ (T.Agrad l') (Icc a₂ (T.t (k + 1)))) :
    ContDiffOn ℝ ∞ (fun s ↦ Reg.siteG T l' s - T.Theta l' s • T.xi l' s)
      (Icc a₂ (T.t (k + 1))) := by
  have hSF := staircase_facts NStar Cg T hT
  have hsub : Icc a₂ (T.t (k + 1)) ⊆ Icc (T.t l') (T.t (k + 1)) := Icc_subset_Icc ha₂k le_rfl
  have hne : ∀ s ∈ Icc a₂ (T.t (k + 1)), T.xiN l' s ≠ 0 := fun s hs ↦
    fan_kit_aux_xi_ne NStar Cg T hT k hk l' hl'1 (by omega) s
      ⟨(hSF.t_strictMono.monotone (show l' - 1 ≤ l' by omega)).trans (hsub hs).1, (hsub hs).2⟩
  have hsite := fan_read1_aux_siteG_smooth NStar Cg hNuni T hT k l' hl'k a₂ ha₂k
  have hu : ContDiffOn ℝ ∞ (fun s ↦
      ((-Real.sin (T.tauTilt l' s)) • e 0 + Real.cos (T.tauTilt l' s) • e 1 : R2))
      (Icc a₂ (T.t (k + 1))) :=
    (((Real.contDiff_sin.comp_contDiffOn hτ).neg.smul contDiffOn_const).add
      ((Real.contDiff_cos.comp_contDiffOn hτ).smul contDiffOn_const))
  have hdes : ContDiffOn ℝ ∞ (fun s ↦ T.Theta l' s • T.xi l' s) (Icc a₂ (T.t (k + 1))) := by
    refine ((hA.neg).smul hu).congr fun s hs ↦ ?_
    rw [(fan_read1_aux_theta_xi NStar Cg T hT k l' hl'1 hl'k s (hsub hs)).2,
      (fan_frame T l' l' s (hne s hs) (hne s hs) 0).1]
    rfl
  exact hsite.sub hdes

/-- The iterated derivatives of a vector coordinate are at most those of the vector. -/
theorem fan_read1_aux_ventry {v : ℝ → R2} {s : Set ℝ} {x : ℝ} {n : ℕ}
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hv : ContDiffWithinAt ℝ n v s x) (i : Fin 2) :
    |iteratedDerivWithin n (fun t ↦ inner ℝ (e i) (v t)) s x| ≤ ‖iteratedDerivWithin n v s x‖ := by
  have hfun : (fun t ↦ inner ℝ (e i) (v t)) = fun t ↦
      (innerSL ℝ (e i : R2)) (v t) := by funext t; simp
  rw [hfun, Layer.timeRows_Xt_aux_clm (innerSL ℝ (e i : R2)) hv hs hx]
  have hei : ‖(e i : R2)‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e]
  calc |(innerSL ℝ (e i : R2)) (iteratedDerivWithin n v s x)| =
        ‖(innerSL ℝ (e i : R2)) (iteratedDerivWithin n v s x)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ‖innerSL ℝ (e i : R2)‖ * ‖iteratedDerivWithin n v s x‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖iteratedDerivWithin n v s x‖ := by rw [innerSL_apply_norm, hei, one_mul]

end SolutionConstruction
end BoussinesqBlowup
