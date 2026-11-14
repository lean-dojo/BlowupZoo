/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanKit
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import PDE.FDeriv.PartialDeriv.Energy

public import EulerBlowup.SolutionConstruction.FanRing.ErrVBase.ConjFactor

/-!
# Base rows of the velocity error

The base site velocity gradient error is smooth and its time derivatives are at most
`C ψ₀(1) varpiS 0 Ufan` (`fanBridge_errV_base_rows`). The proof writes the entries of the base
velocity error in closed form (`fanBridge_errV_base_rows_s_cyl_1_aux_entryForm`) and bounds them
on each stage window from the rows of the conjugation factor. The site rows `SiteRowsRing` and the
window rows are in `EulerBlowup.SolutionConstruction.FanRing.ErrVBase.SiteRows`, the rows of
the conjugation factor in `EulerBlowup.SolutionConstruction.FanRing.ErrVBase.ConjFactor`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace SolutionConstruction
open BoussinesqBlowup.Layer BoussinesqBlowup.Tower BoussinesqBlowup.SolutionConstruction
    EulerBlowup.Ring.Tower
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {K : (R2 → ℝ) → R2 → R2}
    {b : Tower.RingBaseParams g}

/-- The base site velocity gradient in closed form. -/
private theorem fanBridge_errV_base_rows_s_cyl_1_aux_closedFormV {Cn : ℝ → ℝ}
    (T : Tower.TowerData g κc Pr)
    (hB : T.BaseOKRing Cn b)
    (s : ℝ) (hs : 0 ≤ s) (hxc : ‖T.xc s‖ < b.ell0 / 2) :
    Reg.siteD T.pl 0 s =
      ((T.pl.Om0 s * g.r₀ / g.rad (T.xc s)) * Real.cos (T.pl.base.N0 * T.basePhaseOff s)) •
          (innerSL ℝ (T.pl.xiN 0 s)).smulRight (perp (T.pl.xiN 0 s)) -
        ((T.pl.Om0 s * g.r₀ / (T.pl.base.N0 * g.rad (T.xc s) ^ 2)) *
          Real.sin (T.pl.base.N0 * T.basePhaseOff s)) •
          (innerSL ℝ (e 1)).smulRight (perp (T.pl.xiN 0 s)) := by
  have hu := (hB.layer0 s hs).2.1
  simp only at hu
  set ξ : R2 := T.pl.xiN 0 s
  set c : ℝ := T.basePhaseOff s
  set N₀ : ℝ := T.pl.base.N0 with hN₀
  set xc : R2 := T.xc s
  set A : ℝ := T.pl.Om0 s / N₀ ^ 2 * g.r₀ with hA
  have hℓ := b.ell0_pos
  have hδ : 0 < b.ell0 / 2 - ‖xc‖ := by linarith
  have hF1 : ∀ y ∈ Metric.ball xc (b.ell0 / 2 - ‖xc‖), Pr.f (b.ell0⁻¹ • y) = 1 := by
    intro y hy
    apply Pr.hf.eq_one
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hℓ, inv_mul_le_iff₀ hℓ]
    have h1 : ‖y‖ ≤ ‖y - xc‖ + ‖xc‖ := by
      have := norm_add_le (y - xc) xc; rwa [sub_add_cancel] at this
    have h2 : ‖y - xc‖ < b.ell0 / 2 - ‖xc‖ := by rwa [Metric.mem_ball, dist_eq_norm] at hy
    linarith
  set model : R2 → ℝ := fun y ↦ A * Real.cos (N₀ * (inner ℝ ξ (y - xc) + c))
  have hΨeq : ∀ y ∈ Metric.ball xc (b.ell0 / 2 - ‖xc‖),
      (fun y : R2 ↦ T.pl.Om0 s / T.pl.base.N0 ^ 2 * g.r₀ *
        Real.cos (T.pl.base.N0 * (inner ℝ (T.pl.xiN 0 s) (y - T.xc s) + T.basePhaseOff s)) *
          Pr.f (b.ell0⁻¹ • y)) =ᶠ[𝓝 y] model := by
    intro y hy
    filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
    change A * Real.cos (N₀ * (inner ℝ ξ (z - xc) + c)) * Pr.f (b.ell0⁻¹ • z) =
        A * Real.cos (N₀ * (inner ℝ ξ (z - xc) + c))
    rw [hF1 z hz, mul_one]
  have hDmodel : ∀ y : R2, HasFDerivAt model
      ((-(A * N₀ * Real.sin (N₀ * (inner ℝ ξ (y - xc) + c)))) • innerSL ℝ ξ) y := by
    intro y
    have h1 : HasFDerivAt (fun z : R2 ↦ inner ℝ ξ (z - xc) + c) (innerSL ℝ ξ) y := by
      have : HasFDerivAt (fun z : R2 ↦ z - xc) (ContinuousLinearMap.id ℝ R2) y :=
        (hasFDerivAt_id y).sub_const xc
      have h := ((innerSL ℝ ξ).hasFDerivAt).comp y this
      simp only [ContinuousLinearMap.comp_id] at h
      exact h.add_const c
    have h2 : HasFDerivAt (fun z : R2 ↦ N₀ * (inner ℝ ξ (z - xc) + c)) (N₀ • innerSL ℝ ξ) y :=
      h1.const_mul N₀
    have h3 := (Real.hasDerivAt_cos (N₀ * (inner ℝ ξ (y - xc) + c))).comp_hasFDerivAt y h2
    have h4 := h3.const_mul A
    refine h4.congr_fderiv ?_
    rw [smul_smul, smul_smul]
    congr 1
    ring
  have hpd : ∀ y ∈ Metric.ball xc (b.ell0 / 2 - ‖xc‖), ∀ j : Fin 2,
      pd j (fun y : R2 ↦ T.pl.Om0 s / T.pl.base.N0 ^ 2 * g.r₀ *
        Real.cos (T.pl.base.N0 * (inner ℝ (T.pl.xiN 0 s) (y - T.xc s) + T.basePhaseOff s)) *
          Pr.f (b.ell0⁻¹ • y)) y =
        -(A * N₀ * Real.sin (N₀ * (inner ℝ ξ (y - xc) + c))) * ξ j := by
    intro y hy j
    change fderiv ℝ _ y (e j) = _
    rw [(hΨeq y hy).fderiv_eq, (hDmodel y).fderiv]
    simp only [smul_apply, smul_eq_mul]
    have : (innerSL ℝ ξ) (e j) = ξ j := by
      change inner ℝ ξ (e j) = ξ j
      fin_cases j <;> simp [e, EuclideanSpace.inner_single_right]
    rw [this]
  set φ : R2 → ℝ := fun x ↦
      (g.rad (xc + x))⁻¹ * (A * N₀ * Real.sin (N₀ * (inner ℝ ξ x + c))) with hφ
  have hulocal : T.pl.uL 0 s =ᶠ[𝓝 (0 : R2)] fun x ↦ φ x • perp ξ := by
    have h0 : (0 : R2) + xc ∈ Metric.ball xc (b.ell0 / 2 - ‖xc‖) := by
      rw [zero_add]; exact Metric.mem_ball_self hδ
    have hcont : Continuous fun x : R2 ↦ x + xc := continuous_id.add continuous_const
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds h0)] with x hx
    have h := hu (x + xc)
    rw [add_sub_cancel_right] at h
    rw [h]
    change Ring3D.streamVel g.r₀ _ (x + xc) = _
    unfold Ring3D.streamVel perpGrad
    rw [hpd (x + xc) hx 0, hpd (x + xc) hx 1]
    simp only [add_sub_cancel_right, hφ, perp, smul_add, smul_smul, add_comm xc x]
    congr 1 <;> ring_nf
  have hrc : g.rad xc ≠ 0 := by
    have h1 : |xc 1| ≤ ‖xc‖ := by have := PiLp.norm_apply_le xc 1; rwa [Real.norm_eq_abs] at this
    have h2 : ‖xc‖ < g.r₀ / 2 := by
      have := b.ell0_le; have := g.R₀_le; linarith
    change g.r₀ + xc 1 ≠ 0
    have := (abs_le.mp (h1.trans h2.le)).1
    linarith [g.r₀_pos]
  have hN0 : N₀ ≠ 0 := by rw [hN₀]; exact T.pl.base.N0_pos.ne'
  have he1 : ∀ v : R2, (innerSL ℝ (e 1 : R2)) v = v 1 := fun v ↦ by
    change inner ℝ (e 1) v = v 1
    simp [e, EuclideanSpace.inner_single_left]
  have hf₁eq : (fun x : R2 ↦ g.rad (xc + x)) = fun x ↦ g.rad xc + (innerSL ℝ (e 1 : R2)) x := by
    funext x
    change g.r₀ + (xc + x) 1 = (g.r₀ + xc 1) + _
    rw [he1, PiLp.add_apply]; ring
  have hf₁ : HasFDerivAt (fun x : R2 ↦ g.rad (xc + x)) (innerSL ℝ (e 1 : R2)) 0 := by
    rw [hf₁eq]; exact ((innerSL ℝ (e 1 : R2)).hasFDerivAt).const_add _
  have hinv : HasFDerivAt (fun x : R2 ↦ (g.rad (xc + x))⁻¹)
      ((-(g.rad xc ^ 2)⁻¹) • innerSL ℝ (e 1 : R2)) 0 := by
    have h :=
      (hasDerivAt_inv (x := g.rad (xc + 0)) (by rw [add_zero]; exact hrc)).comp_hasFDerivAt
          (0 : R2) hf₁
    rw [add_zero] at h
    exact h
  have hf₂ : HasFDerivAt (fun x : R2 ↦ A * N₀ * Real.sin (N₀ * (inner ℝ ξ x + c)))
      ((A * N₀ * (Real.cos (N₀ * c) * N₀)) • innerSL ℝ ξ) 0 := by
    have h1 : HasFDerivAt (fun z : R2 ↦ inner ℝ ξ z + c) (innerSL ℝ ξ) 0 :=
      ((innerSL ℝ ξ).hasFDerivAt).add_const c
    have h2 : HasFDerivAt (fun z : R2 ↦ N₀ * (inner ℝ ξ z + c)) (N₀ • innerSL ℝ ξ) 0 :=
      h1.const_mul N₀
    have h3 := (Real.hasDerivAt_sin (N₀ * (inner ℝ ξ (0 : R2) + c))).comp_hasFDerivAt (0 : R2) h2
    rw [inner_zero_right, zero_add] at h3
    have h4 := h3.const_mul (A * N₀)
    refine h4.congr_fderiv ?_
    rw [smul_smul, smul_smul]
    congr 1
    ring
  have hφd : HasFDerivAt φ
      ((g.rad xc)⁻¹ • ((A * N₀ * (Real.cos (N₀ * c) * N₀)) • innerSL ℝ ξ) +
        (A * N₀ * Real.sin (N₀ * c)) • ((-(g.rad xc ^ 2)⁻¹) • innerSL ℝ (e 1 : R2))) 0 := by
    have h := hinv.mul hf₂
    simp only [add_zero, inner_zero_right, zero_add] at h
    exact h
  have hud : HasFDerivAt (fun x ↦ φ x • perp ξ)
      (((g.rad xc)⁻¹ • ((A * N₀ * (Real.cos (N₀ * c) * N₀)) • innerSL ℝ ξ) +
        (A * N₀ * Real.sin (N₀ * c)) •
          ((-(g.rad xc ^ 2)⁻¹) • innerSL ℝ (e 1 : R2))).smulRight (perp ξ)) 0 :=
    hφd.smul_const (perp ξ)
  have hsite : Reg.siteD T.pl 0 s =
      (((g.rad xc)⁻¹ • ((A * N₀ * (Real.cos (N₀ * c) * N₀)) • innerSL ℝ ξ) +
        (A * N₀ * Real.sin (N₀ * c)) • ((-(g.rad xc ^ 2)⁻¹) • innerSL ℝ (e 1 : R2))).smulRight
          (perp ξ)) := by
    change fderiv ℝ (T.pl.uL 0 s) 0 = _
    rw [hulocal.fderiv_eq, hud.fderiv]
  rw [hsite]
  ext v i
  simp only [ContinuousLinearMap.smulRight_apply, add_apply, smul_apply,
    sub_apply, smul_eq_mul, PiLp.smul_apply, PiLp.sub_apply, hA]
  field_simp
  ring

/-- The base site velocity error is smooth. -/
private theorem fanBridge_errV_base_rows_s_cyl_1_aux_EsmoothV {Cn : ℝ → ℝ}
    (T : Tower.TowerData g κc Pr)
    (hB : T.BaseOKRing Cn b)
    {T₁ : ℝ} (h0 : 0 < T₁) (hψ : ContDiffOn ℝ ∞ T.pl.ψ (Icc 0 T₁))
    (hxc : ContDiffOn ℝ ∞ T.xc (Icc 0 T₁))
    (hc : ContDiffOn ℝ ∞ T.basePhaseOff (Icc 0 T₁))
    (hcf : ContDiffOn ℝ ∞ (T.conjFactor 0) (Icc 0 T₁))
    (hcore : ∀ s ∈ Icc 0 T₁, ‖T.xc s‖ < b.ell0 / 2) :
    ContDiffOn ℝ ∞ (fun s ↦ Reg.siteD T.pl 0 s - (T.conjFactor 0 s * T.pl.Omega 0 s) •
      Layer.shearCLM (T.pl.xi 0 s))
      (Icc 0 T₁) := by
  have hN0 : T.pl.base.N0 ≠ 0 := T.pl.base.N0_pos.ne'
  have hξ : ContDiffOn ℝ ∞ (fun s ↦ T.pl.xiN 0 s) (Icc 0 T₁) := by
    have : (fun s ↦ T.pl.xiN 0 s) = fun s ↦ (-(Real.sin (T.pl.ψ s))) • (e 0 : R2) +
        (Real.cos (T.pl.ψ s)) • (e 1 : R2) := by
      rfl
    rw [this]
    exact (hψ.sin.neg.smul contDiffOn_const).add (hψ.cos.smul contDiffOn_const)
  have hOm : ContDiffOn ℝ ∞ (fun s ↦ T.pl.Omega 0 s) (Icc 0 T₁) := by
    have : (fun s ↦ T.pl.Omega 0 s) = fun s ↦ κc * T.pl.base.A0 * ∫ τ in (0 : ℝ)..s,
        Real.sin (T.pl.ψ τ) := by
      rfl
    rw [this]
    exact contDiffOn_const.mul (fanBridge_errG_base_rows_s_cyl_8_aux_primitive _ h0 hψ.sin).1
  have hOm0 : ContDiffOn ℝ ∞ (fun s ↦ T.pl.Om0 s) (Icc 0 T₁) := by
    have : (fun s ↦ T.pl.Om0 s) = fun s ↦ T.pl.Omega 0 s := by
      funext s; simp [Tower.TowerData.Omega]
    rw [this]; exact hOm
  have hrad : ContDiffOn ℝ ∞ (fun s ↦ g.rad (T.xc s)) (Icc 0 T₁) := by
    have : (fun s ↦ g.rad (T.xc s)) = fun s ↦
        g.r₀ + (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) (T.xc s) := by
      rfl
    rw [this]
    exact contDiffOn_const.add
        ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hxc)
  have hrad0 : ∀ s ∈ Icc 0 T₁, g.rad (T.xc s) ≠ 0 := by
    intro s hs
    have h1 : |T.xc s 1| ≤ ‖T.xc s‖ := by
      have := PiLp.norm_apply_le (T.xc s) 1; rwa [Real.norm_eq_abs] at this
    have h2 : ‖T.xc s‖ < g.r₀ / 2 := by
      have := hcore s hs; have := b.ell0_le; have := g.R₀_le; have := g.r₀_pos; have :=
        b.ell0_pos; linarith
    change g.r₀ + T.xc s 1 ≠ 0
    have := (abs_le.mp (h1.trans h2.le)).1
    linarith [g.r₀_pos]
  have hperp : ContDiff ℝ ∞ (perp : R2 → R2) := by
    have : (perp : R2 → R2) = fun v ↦
        (-((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) v)) • (e 0 : R2) +
        ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ) v) • (e 1 : R2) := by rfl
    rw [this]
    exact (((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.neg.smul contDiff_const)).add
      (((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff).smul contDiff_const)
  refine contDiffOn_clm_apply.2 fun y ↦ ?_
  have heq :
      EqOn (fun s ↦ (Reg.siteD T.pl 0 s - (T.conjFactor 0 s * T.pl.Omega 0 s) •
        Layer.shearCLM (T.pl.xi 0 s)) y)
      (fun s ↦ ((T.pl.Om0 s * g.r₀ / g.rad (T.xc s)) * Real.cos (T.pl.base.N0 * T.basePhaseOff s) *
        inner ℝ (T.pl.xiN 0 s) y) •
          perp (T.pl.xiN 0 s) -
        ((T.pl.Om0 s * g.r₀ / (T.pl.base.N0 * g.rad (T.xc s) ^ 2)) *
          Real.sin (T.pl.base.N0 * T.basePhaseOff s) * y 1) •
          perp (T.pl.xiN 0 s) -
        (T.conjFactor 0 s * T.pl.Omega 0 s * (‖T.pl.xi 0 s‖ ^ 2)⁻¹ * inner ℝ (T.pl.xi 0 s) y) •
          perp (T.pl.xi 0 s))
      (Icc 0 T₁) := by
    intro s hs
    change (Reg.siteD T.pl 0 s - (T.conjFactor 0 s * T.pl.Omega 0 s) •
        Layer.shearCLM (T.pl.xi 0 s)) y = _
    rw [fanBridge_errV_base_rows_s_cyl_1_aux_closedFormV T hB s hs.1 (hcore s hs)]
    have he1 : (innerSL ℝ (e 1 : R2)) y = y 1 := by
      change inner ℝ (e 1) y = y 1; simp [e, EuclideanSpace.inner_single_left]
    simp only [sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply, Layer.shearCLM,
      he1, smul_smul, innerSL_apply_apply]
  refine ContDiffOn.congr ?_ heq
  have hin : ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (T.pl.xiN 0 s) y) (Icc 0 T₁) :=
    hξ.inner ℝ contDiffOn_const
  have hxi : ContDiffOn ℝ ∞ (fun s ↦ T.pl.xi 0 s) (Icc 0 T₁) := by fun_prop
  have hxin : ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (T.pl.xi 0 s) y) (Icc 0 T₁) :=
    hxi.inner ℝ contDiffOn_const
  have hnorm : ContDiffOn ℝ ∞ (fun s ↦ (‖T.pl.xi 0 s‖ ^ 2)⁻¹) (Icc 0 T₁) := by
    have h1 : ContDiffOn ℝ ∞ (fun s ↦ ‖T.pl.xi 0 s‖ ^ 2) (Icc 0 T₁) := by
      have : (fun s ↦ ‖T.pl.xi 0 s‖ ^ 2) = fun s ↦ inner ℝ (T.pl.xi 0 s) (T.pl.xi 0 s) := by
        norm_num
      rw [this]; exact hxi.inner ℝ hxi
    refine h1.inv fun s _ ↦ ?_
    have hn : ‖T.pl.xi 0 s‖ = |T.pl.base.N0| := by
      change ‖T.pl.N 0 • T.pl.xiN 0 s‖ = _
      rw [norm_smul, Real.norm_eq_abs]
      simp [Tower.TowerData.N, Tower.TowerData.xiN,
          TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2]
    rw [hn]; positivity
  have hpξ : ContDiffOn ℝ ∞ (fun s ↦ perp (T.pl.xiN 0 s)) (Icc 0 T₁) := hperp.comp_contDiffOn hξ
  have hpxi : ContDiffOn ℝ ∞ (fun s ↦ perp (T.pl.xi 0 s)) (Icc 0 T₁) := hperp.comp_contDiffOn hxi
  have hcos : ContDiffOn ℝ ∞ (fun s ↦ Real.cos (T.pl.base.N0 * T.basePhaseOff s)) (Icc 0 T₁) :=
    (contDiffOn_const.mul hc).cos
  have hsin : ContDiffOn ℝ ∞ (fun s ↦ Real.sin (T.pl.base.N0 * T.basePhaseOff s)) (Icc 0 T₁) :=
    (contDiffOn_const.mul hc).sin
  have ha1 : ContDiffOn ℝ ∞ (fun s ↦ T.pl.Om0 s * g.r₀ / g.rad (T.xc s)) (Icc 0 T₁) :=
    (hOm0.mul contDiffOn_const).div hrad hrad0
  have ha2 : ContDiffOn ℝ ∞ (fun s ↦
      T.pl.Om0 s * g.r₀ / (T.pl.base.N0 * g.rad (T.xc s) ^ 2)) (Icc 0 T₁) :=
    (hOm0.mul contDiffOn_const).div (contDiffOn_const.mul (hrad.pow 2)) fun s hs ↦
      mul_ne_zero hN0 (pow_ne_zero 2 (hrad0 s hs))
  exact ((((ha1.mul hcos).mul hin).smul hpξ).sub
      (((ha2.mul hsin).mul contDiffOn_const).smul hpξ)).sub
    ((((hcf.mul hOm).mul hnorm).mul hxin).smul hpxi)

/-- The norm of a linear map of the plane is at most the sum of its entries. -/
private theorem fanBridge_errV_base_rows_s_cyl_1_aux_opNorm (M : R2 →L[ℝ] R2) :
    ‖M‖ ≤ (|M (e 0) 0| + |M (e 0) 1|) + (|M (e 1) 0| + |M (e 1) 1|) :=
  (M.norm_le_sum_norm_apply_single.trans_eq (Fin.sum_univ_two _)).trans
    (add_le_add (norm_le_abs_add_abs _) (norm_le_abs_add_abs _))

/-- Entries of iterated derivatives of a matrix path. -/
theorem fanBridge_errV_base_rows_s_cyl_1_aux_entry {E : ℝ → (R2 →L[ℝ] R2)} {s : Set ℝ}
    (hU : UniqueDiffOn ℝ s)
    (hE : ContDiffOn ℝ ∞ E s) (m : ℕ) {x : ℝ} (hx : x ∈ s) (i j : Fin 2) :
    (iteratedDerivWithin m E s x) (e j) i = iteratedDerivWithin m (fun t ↦ E t (e j) i) s x := by
  have h1 : (fun t ↦ E t (e j) i) =
      (EuclideanSpace.proj i : R2 →L[ℝ] ℝ) ∘ (fun t ↦ E t (e j)) := rfl
  have hEj : ContDiffOn ℝ ∞ (fun t ↦ E t (e j)) s := hE.clm_apply contDiffOn_const
  have hR : iteratedDerivWithin m (fun t ↦ E t (e j) i) s x =
      (EuclideanSpace.proj i : R2 →L[ℝ] ℝ) (iteratedDerivWithin m (fun t ↦ E t (e j)) s x) := by
    rw [h1]
    conv_lhs => rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
      ContinuousLinearMap.iteratedFDerivWithin_comp_left _
        ((hEj x hx).of_le
          (by exact_mod_cast le_top : ((m : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))) hU hx
        (i := m) le_rfl]
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin]
    rfl
  have hL : (iteratedDerivWithin m E s x) (e j) =
      iteratedDerivWithin m (fun t ↦ E t (e j)) s x := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_clm_apply_const_apply hU
        (hE.of_le (by exact_mod_cast le_top : ((m : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)))
        (i := m) le_rfl hx]
  rw [hR, ← hL]
  rfl

/-- Entry bounds `B` on an iterated derivative give the norm bound `4 B`. -/
private theorem fanBridge_errV_base_rows_s_cyl_1_aux_opNorm_rows {E : ℝ → (R2 →L[ℝ] R2)} {s : Set ℝ}
    (hU : UniqueDiffOn ℝ s)
    (hE : ContDiffOn ℝ ∞ E s) (m : ℕ) {x : ℝ} (hx : x ∈ s) {B : ℝ}
    (h : ∀ i j : Fin 2, |iteratedDerivWithin m (fun t ↦ E t (e j) i) s x| ≤ B) :
    ‖iteratedDerivWithin m E s x‖ ≤ 4 * B := by
  have := fanBridge_errV_base_rows_s_cyl_1_aux_opNorm (iteratedDerivWithin m E s x)
  simp only [fanBridge_errV_base_rows_s_cyl_1_aux_entry hU hE m hx] at this
  linarith [h 0 0, h 1 0, h 0 1, h 1 1]

/-- The zero function has every weighted bound. -/
private theorem fanBridge_errV_base_rows_s_cyl_1_aux_bddZero {F : ℝ} {W : ℕ → ℝ} (hF : 0 ≤ F)
    (hW : ∀ m, 0 ≤ W m) (n : ℕ) (s : Set ℝ) :
    Kit.Weight.Bdd F W n (fun _ ↦ (0 : ℝ)) s := by
  intro m _ x _
  have : iteratedDerivWithin m (fun _ : ℝ ↦ (0 : ℝ)) s x = 0 := by norm_num
  rw [this, abs_zero]; exact mul_nonneg hF (hW m)

/-- Weighted rows of the entries of the base velocity error from rows of `q` and the conjugation
factor. -/
private theorem fanBridge_errV_base_rows_s_cyl_1_aux_rowsJV {K Pτ P₀ P PΩ Pq Pcf N₀ r₀ : ℝ}
    {W : ℕ → ℝ}
    {a : ℕ} {a' b' : ℝ}
    (hab : a' < b') (hW : Kit.Weight.SubMult K W) (hW0 : 1 ≤ W 0)
    (τ c Om q cf : ℝ → ℝ) (hτC : ContDiffOn ℝ ∞ τ (Icc a' b'))
    (hτ : Kit.Weight.Bdd Pτ W a τ (Icc a' b')) (hPτ : 0 ≤ Pτ)
    (hcC : ContDiffOn ℝ ∞ c (Icc a' b')) (rate : ℝ → ℝ)
    (hc' : ∀ s ∈ Icc a' b', HasDerivWithinAt (fun s ↦ N₀ * c s) (rate s) (Icc a' b') s)
    (hrate : Kit.Weight.Bdd (P - P₀) (fun m ↦ W (m + 1)) a rate (Icc a' b'))
    (h0 : ∀ s ∈ Icc a' b', |N₀ * c s| ≤ P₀) (hP₀ : 0 ≤ P₀) (hP₀P : P₀ ≤ P)
    (hOmC : ContDiffOn ℝ ∞ Om (Icc a' b'))
    (hOm : Kit.Weight.Bdd PΩ W a Om (Icc a' b')) (hPΩ : 0 ≤ PΩ)
    (hqC : ContDiffOn ℝ ∞ q (Icc a' b')) (hq : Kit.Weight.Bdd Pq W a q (Icc a' b')) (hPq : 0 ≤ Pq)
    (hcfC : ContDiffOn ℝ ∞ cf (Icc a' b')) (hcf : Kit.Weight.Bdd Pcf W a cf (Icc a' b')) :
    let cτ : ℝ := (Pτ + 1) * (2 ^ a * K * (Pτ ^ 2 + 1) + 1) ^ a
    let Xτ : ℝ := Pτ * cτ + cτ
    let cP : ℝ := (P + 1) * (2 ^ a * K * (P ^ 2 + 1) + 1) ^ a
    let CB : ℝ := 2 ^ a * K * PΩ * (2 ^ a * K * Pq * cP) + Pcf
    let CD : ℝ := |(N₀ * r₀)⁻¹| * (2 ^ a * K * (2 ^ a * K * (2 ^ a * K * PΩ * Pq) * Pq) * (P * cP))
    let CE : ℝ := 2 ^ a * K * Xτ * (2 ^ a * K * Xτ * CB + CD)
    ∀ i j : Fin 2, Kit.Weight.Bdd CE W a
      (fun s ↦ (perp ((-Real.sin (τ s)) • (e 0 : R2) + Real.cos (τ s) • (e 1 : R2))) i *
        (((-Real.sin (τ s)) • (e 0 : R2) + Real.cos (τ s) • (e 1 : R2)) j *
          (Om s * (q s * Real.cos (N₀ * c s)) - cf s) -
          (e j : R2) 1 * (Om s * q s ^ 2 * Real.sin (N₀ * c s) * (N₀ * r₀)⁻¹))) (Icc a' b') := by
  intro cτ Xτ cP CB CD CE i j
  have hK := hW.K_pos
  have hWpos : ∀ m, 0 ≤ W m := fun m ↦ (hW.pos m).le
  have top : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ ∞ f (Icc a' b') → ContDiffOn ℝ (a : ℕ∞) f (Icc a' b') :=
    fun h ↦ h.of_le (by exact_mod_cast le_top)
  have hPpos : 0 ≤ P := hP₀.trans hP₀P
  obtain ⟨hsinτ, hcosτ⟩ := fan_kit_aux_sincos hab hW hW0 hτC hPτ a hτ
  have hsinC : ContDiffOn ℝ ∞ (fun s ↦ Real.sin (τ s)) (Icc a' b') :=
    Real.contDiff_sin.comp_contDiffOn hτC
  have hcosC : ContDiffOn ℝ ∞ (fun s ↦ Real.cos (τ s)) (Icc a' b') :=
    Real.contDiff_cos.comp_contDiffOn hτC
  have hcτ0 : 0 ≤ cτ := by positivity
  have hXτ : ∀ f : ℝ → ℝ, (f = fun s ↦ Real.sin (τ s)) ∨ (f = fun s ↦ Real.cos (τ s)) ∨
      (f = fun s ↦ -Real.sin (τ s)) ∨ (f = fun s ↦ -Real.cos (τ s)) →
      ContDiffOn ℝ ∞ f (Icc a' b') ∧ Kit.Weight.Bdd Xτ W a f (Icc a' b') := by
    intro f hf
    have hS' : Kit.Weight.Bdd Xτ W a (fun s ↦ Real.sin (τ s)) (Icc a' b') :=
      fun m hm x hx ↦ (hsinτ m hm x hx).trans
        (mul_le_mul_of_nonneg_right (by change Pτ * cτ ≤ Pτ * cτ + cτ; linarith) (hWpos m))
    have hC' : Kit.Weight.Bdd Xτ W a (fun s ↦ Real.cos (τ s)) (Icc a' b') :=
      fun m hm x hx ↦ (hcosτ m hm x hx).trans (mul_le_mul_of_nonneg_right
        (by change cτ ≤ Pτ * cτ + cτ; nlinarith) (hWpos m))
    have hneg : ∀ g : ℝ → ℝ, ContDiffOn ℝ ∞ g (Icc a' b') → Kit.Weight.Bdd Xτ W a g (Icc a' b') →
        Kit.Weight.Bdd Xτ W a (fun s ↦ -g s) (Icc a' b') := by
      intro g hgC hg
      have h := Kit.Weight.Bdd.const_mul hab (-1) (top hgC) hg
      simp only [abs_neg, abs_one, one_mul, neg_mul, one_mul] at h
      exact h
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨hsinC, hS'⟩
    · exact ⟨hcosC, hC'⟩
    · exact ⟨hsinC.neg, hneg _ hsinC hS'⟩
    · exact ⟨hcosC.neg, hneg _ hcosC hC'⟩
  have hξj : ContDiffOn ℝ ∞ (fun s ↦
      ((-Real.sin (τ s)) • (e 0 : R2) + Real.cos (τ s) • (e 1 : R2)) j) (Icc a' b') ∧
      Kit.Weight.Bdd Xτ W a (fun s ↦
        ((-Real.sin (τ s)) • (e 0 : R2) + Real.cos (τ s) • (e 1 : R2)) j) (Icc a' b') := by
    fin_cases j
    · change ContDiffOn ℝ ∞ (fun s ↦
          ((-Real.sin (τ s)) • (e 0 : R2) + Real.cos (τ s) • (e 1 : R2)) (0 : Fin 2)) (Icc a' b') ∧
        Kit.Weight.Bdd Xτ W a (fun s ↦
          ((-Real.sin (τ s)) • (e 0 : R2) + Real.cos (τ s) • (e 1 : R2)) (0 : Fin 2)) (Icc a' b')
      have : (fun s ↦ ((-Real.sin (τ s)) • (e 0 : R2) + Real.cos (τ s) • (e 1 : R2)) (0 : Fin 2)) =
          fun s ↦ -Real.sin (τ s) := by
        funext s; simp [e]
      rw [this]; exact hXτ _ (Or.inr (Or.inr (Or.inl rfl)))
    · change ContDiffOn ℝ ∞ (fun s ↦
          ((-Real.sin (τ s)) • (e 0 : R2) + Real.cos (τ s) • (e 1 : R2)) (1 : Fin 2)) (Icc a' b') ∧
        Kit.Weight.Bdd Xτ W a (fun s ↦
          ((-Real.sin (τ s)) • (e 0 : R2) + Real.cos (τ s) • (e 1 : R2)) (1 : Fin 2)) (Icc a' b')
      have : (fun s ↦ ((-Real.sin (τ s)) • (e 0 : R2) + Real.cos (τ s) • (e 1 : R2)) (1 : Fin 2)) =
          fun s ↦ Real.cos (τ s) := by
        funext s; simp [e]
      rw [this]; exact hXτ _ (Or.inr (Or.inl rfl))
  have hpi : ContDiffOn ℝ ∞ (fun s ↦
      (perp ((-Real.sin (τ s)) • (e 0 : R2) + Real.cos (τ s) • (e 1 : R2))) i) (Icc a' b') ∧
      Kit.Weight.Bdd Xτ W a (fun s ↦
        (perp ((-Real.sin (τ s)) • (e 0 : R2) + Real.cos (τ s) • (e 1 : R2))) i) (Icc a' b') := by
    fin_cases i
    · change ContDiffOn ℝ ∞ (fun s ↦
          (perp ((-Real.sin (τ s)) • (e 0 : R2) + Real.cos (τ s) • (e 1 : R2))) (0 : Fin 2))
          (Icc a' b') ∧
        Kit.Weight.Bdd Xτ W a (fun s ↦
          (perp ((-Real.sin (τ s)) • (e 0 : R2) + Real.cos (τ s) • (e 1 : R2))) (0 : Fin 2))
          (Icc a' b')
      have :
          (fun s ↦
            (perp ((-Real.sin (τ s)) • (e 0 : R2) + Real.cos (τ s) • (e 1 : R2))) (0 : Fin 2)) =
          fun s ↦ -Real.cos (τ s) := by
        funext s; simp [perp, e]
      rw [this]; exact hXτ _ (Or.inr (Or.inr (Or.inr rfl)))
    · change ContDiffOn ℝ ∞ (fun s ↦
          (perp ((-Real.sin (τ s)) • (e 0 : R2) + Real.cos (τ s) • (e 1 : R2))) (1 : Fin 2))
          (Icc a' b') ∧
        Kit.Weight.Bdd Xτ W a (fun s ↦
          (perp ((-Real.sin (τ s)) • (e 0 : R2) + Real.cos (τ s) • (e 1 : R2))) (1 : Fin 2))
          (Icc a' b')
      have :
          (fun s ↦
            (perp ((-Real.sin (τ s)) • (e 0 : R2) + Real.cos (τ s) • (e 1 : R2))) (1 : Fin 2)) =
          fun s ↦ -Real.sin (τ s) := by
        funext s; simp [perp, e]
      rw [this]; exact hXτ _ (Or.inr (Or.inr (Or.inl rfl)))
  have hcN : Kit.Weight.Bdd P W (a + 1) (fun s ↦ N₀ * c s) (Icc a' b') :=
    Kit.Weight.Bdd.of_deriv hab hc'
      (fun m hm x hx ↦ (hrate m hm x hx).trans (mul_le_mul_of_nonneg_right (by linarith) (hWpos _)))
      (fun s hs ↦
        (h0 s hs).trans ((le_mul_of_one_le_right hP₀ hW0).trans
          (mul_le_mul_of_nonneg_right hP₀P (hWpos 0))))
  have hcNa : Kit.Weight.Bdd P W a (fun s ↦ N₀ * c s) (Icc a' b') :=
    hcN.mono (Nat.le_succ a) le_rfl hW
  have hcNC : ContDiffOn ℝ ∞ (fun s ↦ N₀ * c s) (Icc a' b') := contDiffOn_const.mul hcC
  obtain ⟨hsinN, hcosN⟩ := fan_kit_aux_sincos hab hW hW0 hcNC hPpos a hcNa
  have hcosNC : ContDiffOn ℝ ∞ (fun s ↦ Real.cos (N₀ * c s)) (Icc a' b') :=
    Real.contDiff_cos.comp_contDiffOn hcNC
  have hsinNC : ContDiffOn ℝ ∞ (fun s ↦ Real.sin (N₀ * c s)) (Icc a' b') :=
    Real.contDiff_sin.comp_contDiffOn hcNC
  have hqcos := Kit.Weight.Bdd.mul hab hW (top hqC) (top hcosNC) hq hcosN
  have hOqc := Kit.Weight.Bdd.mul hab hW (top hOmC) (top (hqC.mul hcosNC)) hOm hqcos
  have hncf : Kit.Weight.Bdd Pcf W a (fun s ↦ -cf s) (Icc a' b') := by
    have h := Kit.Weight.Bdd.const_mul hab (-1) (top hcfC) hcf
    simp only [abs_neg, abs_one, one_mul, neg_mul, one_mul] at h
    exact h
  have hB := Kit.Weight.Bdd.add hab (top (hOmC.mul (hqC.mul hcosNC))) (top hcfC.neg) hOqc hncf
  have hBC : ContDiffOn ℝ ∞ (fun s ↦ Om s * (q s * Real.cos (N₀ * c s)) + -cf s) (Icc a' b') :=
    (hOmC.mul (hqC.mul hcosNC)).add hcfC.neg
  have hOq := Kit.Weight.Bdd.mul hab hW (top hOmC) (top hqC) hOm hq
  have hOqq := Kit.Weight.Bdd.mul hab hW (top (hOmC.mul hqC)) (top hqC) hOq hq
  have hOqqs := Kit.Weight.Bdd.mul hab hW (top ((hOmC.mul hqC).mul hqC)) (top hsinNC) hOqq hsinN
  have hD := Kit.Weight.Bdd.const_mul hab ((N₀ * r₀)⁻¹)
      (top (((hOmC.mul hqC).mul hqC).mul hsinNC)) hOqqs
  have hDC : ContDiffOn ℝ ∞ (fun s ↦
      (N₀ * r₀)⁻¹ * (Om s * q s * q s * Real.sin (N₀ * c s))) (Icc a' b') :=
    contDiffOn_const.mul (((hOmC.mul hqC).mul hqC).mul hsinNC)
  have hξB := Kit.Weight.Bdd.mul hab hW (top hξj.1) (top hBC) hξj.2 hB
  have hCD0 : 0 ≤ CD := by positivity
  have hδD : ContDiffOn ℝ ∞ (fun s ↦
      -((e j : R2) 1 * ((N₀ * r₀)⁻¹ * (Om s * q s * q s * Real.sin (N₀ * c s))))) (Icc a' b') ∧
      Kit.Weight.Bdd CD W a (fun s ↦
        -((e j : R2) 1 * ((N₀ * r₀)⁻¹ * (Om s * q s * q s * Real.sin (N₀ * c s)))))
        (Icc a' b') := by
    fin_cases j
    · change ContDiffOn ℝ ∞ (fun s ↦
          -((e (0 : Fin 2) : R2) 1 * ((N₀ * r₀)⁻¹ * (Om s * q s * q s * Real.sin (N₀ * c s)))))
          (Icc a' b') ∧
        Kit.Weight.Bdd CD W a (fun s ↦
          -((e (0 : Fin 2) : R2) 1 * ((N₀ * r₀)⁻¹ * (Om s * q s * q s * Real.sin (N₀ * c s)))))
          (Icc a' b')
      have :
          (fun s ↦
            -((e (0 : Fin 2) : R2) 1 * ((N₀ * r₀)⁻¹ * (Om s * q s * q s * Real.sin (N₀ * c s))))) =
          fun _ ↦ (0 : ℝ) := by
        funext s; simp [e]
      rw [this]; exact ⟨contDiffOn_const,
          fanBridge_errV_base_rows_s_cyl_1_aux_bddZero hCD0 hWpos a _⟩
    · change ContDiffOn ℝ ∞ (fun s ↦
          -((e (1 : Fin 2) : R2) 1 * ((N₀ * r₀)⁻¹ * (Om s * q s * q s * Real.sin (N₀ * c s)))))
          (Icc a' b') ∧
        Kit.Weight.Bdd CD W a (fun s ↦
          -((e (1 : Fin 2) : R2) 1 * ((N₀ * r₀)⁻¹ * (Om s * q s * q s * Real.sin (N₀ * c s)))))
          (Icc a' b')
      have :
          (fun s ↦
            -((e (1 : Fin 2) : R2) 1 * ((N₀ * r₀)⁻¹ * (Om s * q s * q s * Real.sin (N₀ * c s))))) =
          fun s ↦ (-1) * ((N₀ * r₀)⁻¹ * (Om s * q s * q s * Real.sin (N₀ * c s))) := by
        funext s; simp [e]
      rw [this]
      refine ⟨contDiffOn_const.mul hDC, ?_⟩
      have h := Kit.Weight.Bdd.const_mul hab (-1) (top hDC) hD
      simp only [abs_neg, abs_one, one_mul] at h
      exact h
  have hsum := Kit.Weight.Bdd.add hab (top (hξj.1.mul hBC)) (top hδD.1) hξB hδD.2
  have hsumC := (hξj.1.mul hBC).add hδD.1
  have hE := Kit.Weight.Bdd.mul hab hW (top hpi.1) (top hsumC) hpi.2 hsum
  have hfun : (fun s ↦ (perp ((-Real.sin (τ s)) • (e 0 : R2) + Real.cos (τ s) • (e 1 : R2))) i *
        (((-Real.sin (τ s)) • (e 0 : R2) + Real.cos (τ s) • (e 1 : R2)) j *
          (Om s * (q s * Real.cos (N₀ * c s)) - cf s) -
          (e j : R2) 1 * (Om s * q s ^ 2 * Real.sin (N₀ * c s) * (N₀ * r₀)⁻¹))) =
      (fun s ↦ (perp ((-Real.sin (τ s)) • (e 0 : R2) + Real.cos (τ s) • (e 1 : R2))) i *
        (((-Real.sin (τ s)) • (e 0 : R2) + Real.cos (τ s) • (e 1 : R2)) j *
          (Om s * (q s * Real.cos (N₀ * c s)) + -cf s) +
          -((e j : R2) 1 * ((N₀ * r₀)⁻¹ * (Om s * q s * q s * Real.sin (N₀ * c s)))))) := by
    funext s; ring
  rw [hfun]
  refine fun m hm x hx ↦ (hE m hm x hx).trans (mul_le_mul_of_nonneg_right (le_of_eq ?_) (hWpos m))
  show 2 ^ a * K * Xτ * (2 ^ a * K * Xτ *
      (2 ^ a * K * PΩ * (2 ^ a * K * Pq * ((P + 1) * (2 ^ a * K * (P ^ 2 + 1) + 1) ^ a)) + Pcf) +
      CD) = CE
  rfl

/-- The shear map of `N ξ` applied to `y` is `⟨ξ, y⟩ ξ^⊥`. -/
private theorem fanBridge_errV_base_rows_s_cyl_1_aux_shearUnit (ξ : R2) (hξ : ‖ξ‖ = 1) (N : ℝ)
    (hN : N ≠ 0) (y : R2) :
    Layer.shearCLM (N • ξ) y = inner ℝ ξ y • perp ξ := by
  have hperp : perp (N • ξ) = N • perp ξ := by
    ext i; fin_cases i <;> simp [perp, e, smul_add, smul_smul, mul_comm]
  simp only [Layer.shearCLM, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    norm_smul, Real.norm_eq_abs, hξ, mul_one, inner_smul_left, conj_trivial, hperp, smul_smul]
  congr 1
  rw [sq_abs]
  field_simp

/-- The entries of the base velocity error in closed form. -/
private theorem fanBridge_errV_base_rows_s_cyl_1_aux_entryForm {Cn : ℝ → ℝ}
    (T : Tower.TowerData g κc Pr)
    (hB : T.BaseOKRing Cn b)
    (s : ℝ) (hs : 0 ≤ s) (hxc : ‖T.xc s‖ < b.ell0 / 2) (i j : Fin 2) :
    (Reg.siteD T.pl 0 s - (T.conjFactor 0 s * T.pl.Omega 0 s) • Layer.shearCLM (T.pl.xi 0 s))
      (e j) i =
      (perp (T.pl.xiN 0 s)) i *
        ((T.pl.xiN 0 s) j * (T.pl.Om0 s *
          ((g.r₀ / g.rad (T.xc s)) *
            Real.cos (T.pl.base.N0 * T.basePhaseOff s) - T.conjFactor 0 s)) -
          (e j : R2) 1 * (T.pl.Om0 s * (g.r₀ / g.rad (T.xc s)) ^ 2 *
            Real.sin (T.pl.base.N0 * T.basePhaseOff s) *
            (T.pl.base.N0 * g.r₀)⁻¹)) := by
  have hN0 : T.pl.base.N0 ≠ 0 := T.pl.base.N0_pos.ne'
  have hn : ‖T.pl.xiN 0 s‖ = 1 := by
    simp only [Tower.TowerData.xiN, ↓reduceIte];
        exact TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
  have hxi : T.pl.xi 0 s = T.pl.base.N0 • T.pl.xiN 0 s := by
    simp [Tower.TowerData.xi, Tower.TowerData.N]
  have hOm : T.pl.Omega 0 s = T.pl.Om0 s := by simp [Tower.TowerData.Omega]
  rw [fanBridge_errV_base_rows_s_cyl_1_aux_closedFormV T hB s hs hxc, hxi, hOm]
  have he1 : (innerSL ℝ (e 1 : R2)) (e j) = (e j : R2) 1 := by
    change inner ℝ (e 1) (e j) = (e j) 1; simp [e, EuclideanSpace.inner_single_left]
  have hej : (innerSL ℝ (T.pl.xiN 0 s)) (e j) = (T.pl.xiN 0 s) j := by
    change inner ℝ (T.pl.xiN 0 s) (e j) = _
    fin_cases j <;> simp [e, EuclideanSpace.inner_single_right]
  have hej' : inner ℝ (T.pl.xiN 0 s) (e j) = (T.pl.xiN 0 s) j := hej
  have hrc : g.rad (T.xc s) ≠ 0 := by
    have h1 : |T.xc s 1| ≤ ‖T.xc s‖ := by
      have := PiLp.norm_apply_le (T.xc s) 1; rwa [Real.norm_eq_abs] at this
    have h2 : ‖T.xc s‖ < g.r₀ / 2 := by
      have := b.ell0_le; have := g.R₀_le; have := g.r₀_pos; have := b.ell0_pos; linarith
    change g.r₀ + T.xc s 1 ≠ 0
    have := (abs_le.mp (h1.trans h2.le)).1
    linarith [g.r₀_pos]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply, he1, hej,
    fanBridge_errV_base_rows_s_cyl_1_aux_shearUnit _ hn _ hN0, hej', PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- On a stage window the base velocity error has weighted rows. -/
private theorem fanBridge_errV_base_rows_s_cyl_1_aux_stageV {Cn : ℝ → ℝ}
    (T : Tower.TowerData g κc Pr)
    (hB : T.BaseOKRing Cn b)
    (k a₁ : ℕ) {T₂ aS K Pτ Ccmp PΩ Pcf Ru Rq PF PG : ℝ} {Ls Lv : ℕ → ℝ} {w : ℕ → ℝ → R2}
    (H : ConjWindowHyps b T k a₁ T₂ aS K Pτ Ccmp PΩ Ru Rq PF PG Ls Lv w)
    (hk1 : T.pl.t k < T.pl.t (k + 1))
    (hcfC : ContDiffOn ℝ ∞ (fun s ↦ T.conjFactor 0 s) (Icc aS (T.pl.t (k + 1))))
    (hcfrow : ∀ a' b', T.pl.t k < a' → a' < b' → b' < T.pl.t (k + 1) →
      Kit.Weight.Bdd Pcf (fun i ↦ T.pl.Ufan 0 k i) a₁ (fun s ↦
        T.conjFactor 0 s * T.pl.Omega 0 s) (Icc a' b'))
    (hEC : ContDiffOn ℝ ∞ (fun s ↦
      Reg.siteD T.pl 0 s - (T.conjFactor 0 s * T.pl.Omega 0 s) • Layer.shearCLM (T.pl.xi 0 s))
      (Icc 0 (T.pl.t (k + 1)))) :
    let cτ : ℝ := (Pτ + 1) * (2 ^ a₁ * K * (Pτ ^ 2 + 1) + 1) ^ a₁
    let Xτ : ℝ := Pτ * cτ + cτ
    let P : ℝ := 1 + (2 ^ a₁ * K * (Pτ * cτ) + 2 ^ a₁ * K * cτ) * ((a₁ + 1) * Ccmp)
    let cP : ℝ := (P + 1) * (2 ^ a₁ * K * (P ^ 2 + 1) + 1) ^ a₁
    let Pq : ℝ := |g.r₀| * Rq
    let CB : ℝ := 2 ^ a₁ * K * PΩ * (2 ^ a₁ * K * Pq * cP) + Pcf
    let CD : ℝ := |(T.pl.base.N0 * g.r₀)⁻¹| *
      (2 ^ a₁ * K * (2 ^ a₁ * K * (2 ^ a₁ * K * PΩ * Pq) * Pq) * (P * cP))
    let CE : ℝ := 2 ^ a₁ * K * Xτ * (2 ^ a₁ * K * Xτ * CB + CD)
    ∀ i ≤ a₁, ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
      ‖iteratedDerivWithin i (fun s ↦
        Reg.siteD T.pl 0 s - (T.conjFactor 0 s * T.pl.Omega 0 s) • Layer.shearCLM (T.pl.xi 0 s))
        (Ici 0) t'‖ ≤ 4 * CE * T.pl.Ufan 0 k i := by
  intro cτ Xτ P cP Pq CB CD CE i hi t' ht'
  have hwin := conjWindow_rows T hB H
  obtain ⟨h0k, h12, hxc, hcC, -, hcore, hW, hW0, -, haS0, haS, hτC, hPτ, hτrow, -, -, -, -, -,
      hCcmp0, -, hc0, hN0,
    hOmC, hPΩ, hOmrow, -, -, -, -, hRq0, -⟩ := H
  set W : ℕ → ℝ := fun i ↦ T.pl.Ufan 0 k i
  set N₀ : ℝ := T.pl.base.N0
  set c : ℝ → ℝ := T.basePhaseOff
  set τ : ℝ → ℝ := T.pl.tauTilt 0
  have hKpos := hW.K_pos
  have hT1pos : 0 < T.pl.t (k + 1) := h0k.trans hk1
  have hr0 := g.r₀_pos
  have hP1 : 1 ≤ P := by
    change 1 ≤ 1 + (2 ^ a₁ * K * (Pτ * cτ) + 2 ^ a₁ * K * cτ) * ((a₁ + 1) * Ccmp)
    have : 0 ≤ (2 ^ a₁ * K * (Pτ * cτ) + 2 ^ a₁ * K * cτ) * ((a₁ + 1) * Ccmp) := by positivity
    linarith
  have hξn : ∀ s, ‖T.pl.xiN 0 s‖ = 1 := fun s ↦ by
    simp only [Tower.TowerData.xiN, ↓reduceIte];
        exact TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
  have hξne : ∀ s, T.pl.xiN 0 s ≠ 0 := fun s h0 ↦ by
    have h1 := hξn s; rw [h0, norm_zero] at h1; exact zero_ne_one h1
  have hframe : ∀ s, T.pl.xiN 0 s = (-Real.sin (τ s)) • (e 0 : R2) + Real.cos (τ s) • (e 1 : R2) :=
    fun s ↦ by
    have h := (fan_frame T.pl 0 0 s (hξne s) (hξne s) 0).1
    rw [unitVec, hξn s, div_one, one_smul] at h
    exact h
  set u : ℝ → ℝ := fun s ↦ g.rad (T.xc s)
  have hueq : u = fun s ↦ g.r₀ + (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) (T.xc s) := by
    funext s; rfl
  have huC0 : ContDiffOn ℝ ∞ u (Icc 0 T₂) := by
    rw [hueq]; exact contDiffOn_const.add
        ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hxc)
  have hubnd : ∀ s ∈ Icc 0 (T.pl.t (k + 1)), g.r₀ / 2 ≤ |u s| ∧ |u s| ≤ 2 * g.r₀ := by
    intro s hs
    have h1 : |T.xc s 1| ≤ ‖T.xc s‖ := by
      have := PiLp.norm_apply_le (T.xc s) 1; rwa [Real.norm_eq_abs] at this
    have h2 : ‖T.xc s‖ < g.r₀ / 2 := by
      have := hcore s hs; have := b.ell0_le; have := g.R₀_le; have := b.ell0_pos; linarith
    have h3 := abs_le.mp (h1.trans h2.le)
    have hu : u s = g.r₀ + T.xc s 1 := rfl
    rw [hu, abs_of_pos (by linarith)]
    constructor <;> linarith
  have hu0 : ∀ s ∈ Icc 0 (T.pl.t (k + 1)), u s ≠ 0 := fun s hs h ↦ by grind
  set q : ℝ → ℝ := fun s ↦ g.r₀ * (u s)⁻¹
  have hqeq : ∀ s, g.r₀ / g.rad (T.xc s) = q s := fun s ↦ div_eq_mul_inv _ _
  set cfΩ : ℝ → ℝ := fun s ↦ T.conjFactor 0 s * T.pl.Omega 0 s with hcfΩ
  have hOmeq : ∀ s, T.pl.Omega 0 s = T.pl.Om0 s := fun s ↦ by simp [Tower.TowerData.Omega]
  set gE : Fin 2 → Fin 2 → ℝ → ℝ := fun i j s ↦
    (perp ((-Real.sin (τ s)) • (e 0 : R2) + Real.cos (τ s) • (e 1 : R2))) i *
      (((-Real.sin (τ s)) • (e 0 : R2) + Real.cos (τ s) • (e 1 : R2)) j *
        (T.pl.Omega 0 s * (q s * Real.cos (N₀ * c s)) - cfΩ s) -
        (e j : R2) 1 * (T.pl.Omega 0 s * q s ^ 2 * Real.sin (N₀ * c s) * (N₀ * g.r₀)⁻¹)) with hgE
  have hEform : ∀ s ∈ Icc 0 (T.pl.t (k + 1)), ∀ i j : Fin 2,
      (Reg.siteD T.pl 0 s - (T.conjFactor 0 s * T.pl.Omega 0 s) •
        Layer.shearCLM (T.pl.xi 0 s)) (e j)
        i = gE i j s := by
    intro s hs i j
    rw [fanBridge_errV_base_rows_s_cyl_1_aux_entryForm T hB s hs.1 (hcore s hs) i j, hframe s]
    simp only [hgE, hcfΩ, hqeq, hOmeq]
    ring
  have hsubS : Icc aS (T.pl.t (k + 1)) ⊆ Icc 0 (T.pl.t (k + 1)) := Icc_subset_Icc haS0 le_rfl
  have hsub2 : Icc 0 (T.pl.t (k + 1)) ⊆ Icc 0 T₂ := Icc_subset_Icc le_rfl h12.le
  have huCS : ContDiffOn ℝ ∞ u (Icc aS (T.pl.t (k + 1))) := huC0.mono (hsubS.trans hsub2)
  have hqCS : ContDiffOn ℝ ∞ q (Icc aS (T.pl.t (k + 1))) :=
    contDiffOn_const.mul (huCS.inv fun s hs ↦ hu0 s (hsubS hs))
  have hcCS : ContDiffOn ℝ ∞ c (Icc aS (T.pl.t (k + 1))) := hcC.mono hsubS
  have hcfΩC : ContDiffOn ℝ ∞ cfΩ (Icc aS (T.pl.t (k + 1))) := hcfC.mul hOmC
  have hsinC : ContDiffOn ℝ ∞ (fun s ↦ Real.sin (τ s)) (Icc aS (T.pl.t (k + 1))) :=
    Real.contDiff_sin.comp_contDiffOn hτC
  have hcosC : ContDiffOn ℝ ∞ (fun s ↦ Real.cos (τ s)) (Icc aS (T.pl.t (k + 1))) :=
    Real.contDiff_cos.comp_contDiffOn hτC
  have hcosNC : ContDiffOn ℝ ∞ (fun s ↦ Real.cos (N₀ * c s)) (Icc aS (T.pl.t (k + 1))) :=
    Real.contDiff_cos.comp_contDiffOn (contDiffOn_const.mul hcCS)
  have hsinNC : ContDiffOn ℝ ∞ (fun s ↦ Real.sin (N₀ * c s)) (Icc aS (T.pl.t (k + 1))) :=
    Real.contDiff_sin.comp_contDiffOn (contDiffOn_const.mul hcCS)
  have hpri : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun s ↦
      (perp ((-Real.sin (τ s)) • (e 0 : R2) + Real.cos (τ s) • (e 1 : R2))) i)
      (Icc aS (T.pl.t (k + 1))) := by
    intro i
    fin_cases i
    · have :
          (fun s ↦
            (perp ((-Real.sin (τ s)) • (e 0 : R2) + Real.cos (τ s) • (e 1 : R2))) (0 : Fin 2)) =
          fun s ↦ -Real.cos (τ s) := by funext s; simp [perp, e]
      change ContDiffOn ℝ ∞ (fun s ↦
          (perp ((-Real.sin (τ s)) • (e 0 : R2) + Real.cos (τ s) • (e 1 : R2))) (0 : Fin 2)) _
      rw [this]; exact hcosC.neg
    · have :
          (fun s ↦
            (perp ((-Real.sin (τ s)) • (e 0 : R2) + Real.cos (τ s) • (e 1 : R2))) (1 : Fin 2)) =
          fun s ↦ -Real.sin (τ s) := by funext s; simp [perp, e]
      change ContDiffOn ℝ ∞ (fun s ↦
          (perp ((-Real.sin (τ s)) • (e 0 : R2) + Real.cos (τ s) • (e 1 : R2))) (1 : Fin 2)) _
      rw [this]; exact hsinC.neg
  have hgC : ∀ i j : Fin 2, ContDiffOn ℝ ∞ (gE i j) (Icc aS (T.pl.t (k + 1))) := by fun_prop
  have hJ : ∀ a' b', T.pl.t k < a' → a' < b' → b' < T.pl.t (k + 1) →
      ∀ i j : Fin 2, Kit.Weight.Bdd CE W a₁ (gE i j) (Icc a' b') := by
    intro a' b' hka hab hbk
    obtain ⟨⟨rate, _, hc', hrate⟩, -, huiC, huinvJ⟩ := hwin a' b' hka hab hbk
    have hJsub : Icc a' b' ⊆ Icc 0 (T.pl.t (k + 1)) := Icc_subset_Icc (h0k.le.trans hka.le) hbk.le
    have hJsubS : Icc a' b' ⊆ Icc aS (T.pl.t (k + 1)) := Icc_subset_Icc (haS.le.trans hka.le) hbk.le
    have hJo : ∀ s ∈ Icc a' b', s ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)) := fun s hs ↦
      ⟨lt_of_lt_of_le hka hs.1, lt_of_le_of_lt hs.2 hbk⟩
    have top : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ ∞ f (Icc a' b') → ContDiffOn ℝ (a₁ : ℕ∞) f (Icc a' b') :=
      fun h ↦ h.of_le (by exact_mod_cast le_top)
    have hτJ : Kit.Weight.Bdd Pτ W a₁ τ (Icc a' b') :=
      fan_kit_aux_read hτC haS0 (haS.trans hka) hab hbk (fun i hi x hx ↦ hτrow i hi x (hJo x hx))
    have hOmJ : Kit.Weight.Bdd PΩ W a₁ (T.pl.Omega 0) (Icc a' b') :=
      fan_kit_aux_read hOmC haS0 (haS.trans hka) hab hbk (fun i hi x hx ↦ hOmrow i hi x (hJo x hx))
    have hcfJ : Kit.Weight.Bdd Pcf W a₁ cfΩ (Icc a' b') := hcfrow a' b' hka hab hbk
    have h0J : ∀ s ∈ Icc a' b', |N₀ * c s| ≤ 1 := fun s hs ↦ hc0 s (hJsub hs)
    have hqJ : Kit.Weight.Bdd Pq W a₁ q (Icc a' b') :=
      Kit.Weight.Bdd.const_mul hab g.r₀ (top huiC) huinvJ
    have hE := fanBridge_errV_base_rows_s_cyl_1_aux_rowsJV (N₀ := N₀)
        (r₀ := g.r₀) hab hW hW0 τ c (T.pl.Omega 0) q cfΩ
      (hτC.mono hJsubS) hτJ hPτ (hcCS.mono hJsubS) rate hc' (by omega)
      h0J zero_le_one hP1 (hOmC.mono hJsubS) hOmJ hPΩ (hqCS.mono hJsubS) hqJ (by positivity)
        (hcfΩC.mono hJsubS) hcfJ
    intro i j
    exact hE i j
  have hglue : ∀ i₀ j₀ : Fin 2, |iteratedDerivWithin i (gE i₀ j₀) (Ici 0) t'| ≤
      CE * W i := fun i₀ j₀ ↦
    fan_kit_aux_glue (i := i) haS0 haS hk1 (hgC i₀ j₀) (fun a' b' hka hab hbk x hx ↦
      hJ a' b' hka hab hbk i₀ j₀ i hi x hx) t' ht'
  have ht'0 : (0 : ℝ) ≤ t' := h0k.le.trans ht'.1
  have hsetEq : Icc 0 (T.pl.t (k + 1)) =ᶠ[𝓝 t'] Ici 0 := by
    filter_upwards [Iio_mem_nhds ht'.2] with w hw
    apply propext
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (mem_Iio.1 hw).le⟩⟩
  rw [← iteratedDerivWithin_congr_set hsetEq i]
  have hUI : UniqueDiffOn ℝ (Icc 0 (T.pl.t (k + 1))) := uniqueDiffOn_Icc hT1pos
  rw [show 4 * CE * T.pl.Ufan 0 k i = 4 * (CE * W i) by ring]
  refine fanBridge_errV_base_rows_s_cyl_1_aux_opNorm_rows hUI hEC i ⟨ht'0, ht'.2.le⟩ fun i₀ j₀ ↦ ?_
  rw [iteratedDerivWithin_congr_set hsetEq i]
  have hev :
      (fun s ↦ (Reg.siteD T.pl 0 s - (T.conjFactor 0 s * T.pl.Omega 0 s) •
        Layer.shearCLM (T.pl.xi 0 s)) (e j₀) i₀)
      =ᶠ[𝓝[Ici 0] t'] gE i₀ j₀ := by
    have : Icc 0 (T.pl.t (k + 1)) ∈ 𝓝[Ici 0] t' := by
      have h1 : Iio (T.pl.t (k + 1)) ∈ 𝓝 t' := Iio_mem_nhds ht'.2
      filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with s hs hs0
      exact ⟨hs0, (mem_Iio.1 hs).le⟩
    filter_upwards [this] with s hs
    exact hEform s hs i₀ j₀
  rw [hev.iteratedDerivWithin_eq (hEform t' ⟨ht'0, ht'.2.le⟩ i₀ j₀)]
  exact hglue i₀ j₀

/-- The base conjugation factor is smooth. -/
private theorem fanBridge_errV_base_rows_s_cyl_1_aux_cfSmooth {Cn : ℝ → ℝ}
    (T : Tower.TowerData g κc Pr)
    (hB : T.BaseOKRing Cn b) {T₁ : ℝ}
    (ht0 : T.pl.t 0 = 0) (hnode : ContDiffOn ℝ ∞ (T.node 0) (Icc 0 T₁)) :
    ContDiffOn ℝ ∞ (fun s ↦ T.conjFactor 0 s) (Icc 0 T₁) := by
  have hden : g.rad (T.node 0 (T.pl.tIn 0)) = g.r₀ := by
    have : T.pl.tIn 0 = 0 := by change T.pl.t (0 - 1) = 0; simpa using ht0
    rw [this, hB.node_zero]
    change g.r₀ + (0 : R2) 1 = g.r₀
    simp
  have : (fun s ↦ T.conjFactor 0 s) = fun s ↦
      (g.r₀ + (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) (T.node 0 s)) / g.r₀ := by
    funext s; unfold Tower.TowerData.conjFactor; rw [hden]; rfl
  rw [this]
  exact (contDiffOn_const.add
      ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hnode)).div_const _

/-- Core of `fanBridge_errV_base_rows` on every stage window. -/
private theorem fanBridge_errV_base_rows_s_cyl_1_aux_mainV (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (n a₁ : ℕ) (ha₁ : a₁ ≤ n + 1) (hsites : LayersStructGaugeRing Cr Cg K hK χ₀ hχ T n)
    (hsmooth : ∀ k, 1 ≤ k → ∃ a < T.pl.t k, (∀ l, l ≤ k →
      ContDiffOn ℝ ∞ (T.pl.tauTilt l) (Icc a (T.pl.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (T.pl.Omega l) (Icc a (T.pl.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (T.pl.Agrad l) (Icc a (T.pl.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (fun x ↦ ‖T.pl.xiN l x‖) (Icc a (T.pl.t (k + 1)))) ∧
      ContDiffOn ℝ ∞ (T.pl.Strue k) (Icc a (T.pl.t (k + 1))))
    (hxc : ∀ k, ContDiffOn ℝ ∞ T.xc (Icc 0 (T.pl.t (k + 1))))
    (hnode0 : ∀ k, ContDiffOn ℝ ∞ (T.node 0) (Icc 0 (T.pl.t (k + 1))))
    (hψ1le : T.pl.psi0 1 ≤ 1)
    (hlcut : ∀ l, 1 ≤ l → ∀ k₂, 2 ≤ k₂ → l ≤ k₂ → ∀ c : Fin 2,
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.pl.tIn l ≤ z.1 then T.pl.uL l z.1 z.2 c else 0)
        (Iic (T.pl.t k₂) ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)))
    (htilt0 : ∃ C : ℝ, ∀ i ≤ a₁, ∀ k, 1 ≤ k → ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
      t' < T.pl.Tstar →
      |iteratedDerivWithin i (T.pl.tauTilt 0) (Ici 0) t'| ≤ C * ∑ m ∈ Finset.Icc 0 k,
          T.pl.psi0 (m + 1) * T.pl.varpiS m ^ i)
    (hshear0 : ∃ C : ℝ, ∀ i ≤ a₁, ∀ k, 1 ≤ k → ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
          t' < T.pl.Tstar →
      |iteratedDerivWithin i (T.pl.Omega 0) (Ici 0) t'| ≤ C * T.pl.sigmaFlat 0 * T.pl.Ufan 0 k i)
    (hconj : ∃ Mc : ℝ, 0 ≤ Mc ∧ ∀ k, 1 ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
          b' < T.pl.t (k + 1) →
      ContDiffOn ℝ ∞ (fun s ↦ T.conjFactor 0 s * T.pl.Omega 0 s) (Icc a' b') ∧
      Kit.Weight.Bdd (Mc * T.pl.sigmaFlat 0) (fun i ↦ T.pl.Ufan 0 k i) a₁ (fun s ↦
          T.conjFactor 0 s * T.pl.Omega 0 s) (Icc a' b'))
    (hcmp : ∀ (Kc : ℝ), 1 ≤ Kc → ∀ (Ls Lv Ls' Lv' : ℕ → ℝ),
      (∀ m, 1 ≤ m → 0 ≤ Ls m ∧ Ls m ≤ Kc * (envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m)) →
      (∀ m, 1 ≤ m → 0 ≤ Lv m ∧ Lv m ≤
          Kc * (T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * T.gaugeL Cg m)) →
      (∀ m, 1 ≤ m → 0 ≤ Ls' m ∧
          Ls' m ≤ Kc * ((envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) * T.pl.N m ^
            (3 / 4 * (T.pl.P m).β))) →
      (∀ m, 1 ≤ m → 0 ≤ Lv' m ∧
          Lv' m ≤ Kc * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2)) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ j ≤ n + 1,
        T.pl.base.N0 * (∑ l ∈ Finset.Icc 1 k,
          Ls l ^ j * Lv l + Ls' (k + 1) ^ (j + 1) * Lv' (k + 1)) ≤
          C * T.pl.psi0 1 * T.pl.Ufan 0 k j)
    (hD : T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cg 1 ≤ b.ell0 / 4)
    (hN0D : T.pl.base.N0 * (T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cg 1) ≤ 1)
    (hϖ0 : 1 ≤ T.pl.varpiS 0) :
    (∀ k, 1 ≤ k → ContDiffOn ℝ ∞
      (fun s ↦ Reg.siteD T.pl 0 s - (T.conjFactor 0 s * T.pl.Omega 0 s) •
          Layer.shearCLM (T.pl.xi 0 s))
          (Icc 0 (T.pl.t (k + 1)))) ∧
    ∃ C : ℝ, ∀ i ≤ a₁, ∀ k, 1 ≤ k → ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
      ‖iteratedDerivWithin i (fun s ↦
          Reg.siteD T.pl 0 s - (T.conjFactor 0 s * T.pl.Omega 0 s) • Layer.shearCLM (T.pl.xi 0 s))
        (Ici 0) t'‖ ≤ C * T.pl.psi0 1 * T.pl.varpiS 0 * T.pl.Ufan 0 k i := by
  have hB := hT.base
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  obtain ⟨_, _, hpos, -, -, ⟨CU, hU⟩, hcur_eq, -, hshift, -, -, -⟩ :=
    SolutionConstruction.fan_currency NStar T.pl hT.toCore
  have ht0 : T.pl.t 0 = 0 := hSF.t_zero
  have htpos : ∀ k, 1 ≤ k → 0 < T.pl.t k := fun k hk ↦ by
    have := hSF.t_strictMono (show 0 < k by omega); rwa [ht0] at this
  have hψ1 : 0 < T.pl.psi0 1 := (hpos 0).1
  have hϖ1 : 0 < T.pl.varpiS 0 := (hpos 0).2.1
  have hσ0 : 0 < T.pl.sigmaFlat 0 := (hpos 0).2.2
  have hN0 : 0 < T.pl.base.N0 := by
    have h1 := hB.N0_ge; rw [hB.normalisation] at h1
    have : (0 : ℝ) < Real.sqrt 1e5 := Real.sqrt_pos.2 (by norm_num)
    linarith
  have hr0 := g.r₀_pos
  have hψC : ∀ k, 1 ≤ k → ContDiffOn ℝ ∞ T.pl.ψ (Icc 0 (T.pl.t (k + 1))) := fun k hk ↦ by
    obtain ⟨hD', hrun⟩ := hT.run k hk; exact hrun.smooth
  have hvel : ∀ k, ContDiffOn ℝ ∞ T.xcDot (Icc 0 (T.pl.t (k + 1))) := fun k ↦ by
    have h12 : T.pl.t (k + 1) < T.pl.t (k + 2) := hSF.t_strictMono (by omega)
    have hU₂ : UniqueDiffOn ℝ (Icc 0 (T.pl.t (k + 2))) :=
      uniqueDiffOn_Icc ((htpos (k + 1) (by omega)).trans h12)
    have hdx := ((contDiffOn_infty_iff_derivWithin hU₂).1 (hxc (k + 1))).2
    refine (hdx.mono (Icc_subset_Icc le_rfl h12.le)).congr fun s hs ↦ ?_
    change derivWithin T.xc (Ici 0) s = _
    apply derivWithin_congr_set
    filter_upwards [Iio_mem_nhds (lt_of_le_of_lt hs.2 h12)] with u hu
    apply propext
    exact ⟨fun h ↦ ⟨h, (mem_Iio.1 hu).le⟩, fun h ↦ h.1⟩
  have hdTot : ∀ k, ∀ s ∈ Icc 0 (T.pl.t (k + 1)), T.dTot 0 s ≤
      T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cg 1 := by
    intro k s hs
    have hk1 : T.pl.t (k + 1) ∈ T.pl.I (k + 1) :=
      ⟨le_rfl, (hSF.t_strictMono (Nat.lt_succ_self _)).le⟩
    refine le_trans ?_ (hT.dtot (k + 1) _ hk1)
    change (∫ u in (0 : ℝ)..s, ‖T.xcDot u‖) ≤ ∫ u in (0 : ℝ)..T.pl.t (k + 1), ‖T.xcDot u‖
    have hc := (hvel k).continuousOn.norm
    have h1 : IntervalIntegrable (fun u ↦ ‖T.xcDot u‖) volume 0 s :=
      (hc.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1
    have h2 : IntervalIntegrable (fun u ↦ ‖T.xcDot u‖) volume s (T.pl.t (k + 1)) :=
      (hc.mono (Icc_subset_Icc hs.1 le_rfl)).intervalIntegrable_of_Icc hs.2
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have : 0 ≤ ∫ u in s..T.pl.t (k + 1), ‖T.xcDot u‖ :=
      intervalIntegral.integral_nonneg hs.2 fun u _ ↦ norm_nonneg _
    linarith
  have hcore : ∀ k, ∀ s ∈ Icc 0 (T.pl.t (k + 1)), ‖T.xc s‖ < b.ell0 / 2 := by
    intro k s hs
    have h1 := (Tower.site_within_dTot T s hs.1 hB.xc_zero
      (((hxc k).mono (Icc_subset_Icc le_rfl hs.2)).of_le (by norm_num))).1
    have hℓ := b.ell0_pos
    linarith [hdTot k s hs]
  have hcs : ∀ k, 1 ≤ k → ContDiffOn ℝ ∞ T.basePhaseOff (Icc 0 (T.pl.t (k + 1))) ∧
      (∀ s ∈ Icc 0 (T.pl.t (k + 1)), derivWithin T.basePhaseOff (Icc 0 (T.pl.t (k + 1))) s =
        inner ℝ (T.pl.xiN 0 s) (T.xcDot s)) ∧
      ContDiffOn ℝ ∞ T.xcDot (Icc 0 (T.pl.t (k + 1))) := fun k hk ↦
    fanBridge_conjFactor_rows_s_pot_12_aux_c1_csmooth T (htpos (k + 1) (by omega))
      (hSF.t_strictMono (by omega : k + 1 < k + 2))
      (hψC k hk) (hxc (k + 1))
  have hc0 : ∀ k, 1 ≤ k → ∀ s ∈ Icc 0 (T.pl.t (k + 1)), |T.pl.base.N0 * T.basePhaseOff s| ≤ 1 := by
    intro k hk s hs
    have hξC : ContinuousOn (fun u ↦ T.pl.xiN 0 u) (Icc 0 (T.pl.t (k + 1))) := by
      have : (fun u ↦ T.pl.xiN 0 u) = fun u ↦ frameE2 (T.pl.ψ u) := by
        funext u; simp [Tower.TowerData.xiN]
      rw [this]; unfold frameE2
      have hψc := (hψC k hk).continuousOn
      exact ((Real.continuous_sin.comp_continuousOn hψc).neg.smul continuousOn_const).add
        ((Real.continuous_cos.comp_continuousOn hψc).smul continuousOn_const)
    have hg : ContinuousOn (fun u ↦ inner ℝ (T.pl.xiN 0 u) (T.xcDot u)) (Icc 0 (T.pl.t (k + 1))) :=
      hξC.inner (hvel k).continuousOn
    have hcb := fanBridge_errG_base_rows_s_cyl_8_aux_cbound T hg (hvel k).continuousOn s hs
    rw [abs_mul, abs_of_pos hN0]
    calc T.pl.base.N0 * |T.basePhaseOff s| ≤
          T.pl.base.N0 * (T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cg 1) :=
          mul_le_mul_of_nonneg_left (hcb.trans (hdTot k s hs)) hN0.le
      _ ≤ 1 := hN0D
  have hcfC : ∀ k, ContDiffOn ℝ ∞ (fun s ↦ T.conjFactor 0 s) (Icc 0 (T.pl.t (k + 1))) := fun k ↦
    fanBridge_errV_base_rows_s_cyl_1_aux_cfSmooth T hB ht0 (hnode0 k)
  have hEsm : ∀ k, 1 ≤ k → ContDiffOn ℝ ∞
      (fun s ↦ Reg.siteD T.pl 0 s - (T.conjFactor 0 s * T.pl.Omega 0 s) •
        Layer.shearCLM (T.pl.xi 0 s))
        (Icc 0 (T.pl.t (k + 1))) :=
    fun k hk ↦ fanBridge_errV_base_rows_s_cyl_1_aux_EsmoothV T hB (htpos (k + 1) (by omega))
      (hψC k hk) (hxc k) (hcs k hk).1
      (hcfC k) (hcore k)
  refine ⟨hEsm, ?_⟩
  obtain ⟨Ccmp, hCcmp0, hlay⟩ := xcDot_layer_rows_ring NStar Cr Cg K hK χ₀ hχ η T hT n a₁ ha₁
    (hsites.nodeVel_rows ha₁) hlcut hcmp hϖ0
  obtain ⟨Ct, hCt⟩ := htilt0
  obtain ⟨Cs, hCs⟩ := hshear0
  obtain ⟨Mc, _, hMc⟩ := hconj
  set Pτ : ℝ := |Ct|
  set PΩ : ℝ := |Cs| * T.pl.sigmaFlat 0 with hPΩ
  set Pcf : ℝ := Mc * T.pl.sigmaFlat 0
  have hPΩ0 : 0 ≤ PΩ := by positivity
  obtain ⟨PF, hPF⟩ : ∃ PF : ℝ, PF = T.pl.base.N0⁻¹ * ((a₁ + 1) * Ccmp) := ⟨_, rfl⟩
  obtain ⟨PG, hPG⟩ : ∃ PG : ℝ, PG =
      2 ^ a₁ * CU * (2 ^ a₁ * CU * (|g.r₀ / T.pl.base.N0| * PΩ) *
        ((1 + (2 ^ a₁ * CU * (Pτ * ((Pτ + 1) * (2 ^ a₁ * CU * (Pτ ^ 2 + 1) + 1) ^ a₁)) +
          2 ^ a₁ * CU * ((Pτ + 1) * (2 ^ a₁ * CU * (Pτ ^ 2 + 1) + 1) ^ a₁)) * ((a₁ + 1) * Ccmp)) *
      (((1 + (2 ^ a₁ * CU * (Pτ * ((Pτ + 1) * (2 ^ a₁ * CU * (Pτ ^ 2 + 1) + 1) ^ a₁)) +
        2 ^ a₁ * CU * ((Pτ + 1) * (2 ^ a₁ * CU * (Pτ ^ 2 + 1) + 1) ^ a₁)) * ((a₁ + 1) * Ccmp)) +
      1) *
      (2 ^ a₁ * CU *
        ((1 + (2 ^ a₁ * CU * (Pτ * ((Pτ + 1) * (2 ^ a₁ * CU * (Pτ ^ 2 + 1) + 1) ^ a₁)) +
          2 ^ a₁ * CU * ((Pτ + 1) * (2 ^ a₁ * CU * (Pτ ^ 2 + 1) + 1) ^ a₁)) * ((a₁ + 1) * Ccmp)) ^
      2 + 1) + 1) ^ a₁))) * (Pτ * ((Pτ + 1) * (2 ^ a₁ * CU * (Pτ ^ 2 + 1) + 1) ^ a₁)) := ⟨_, rfl⟩
  obtain ⟨Ru, hRu0, hRu⟩ :=
    fanBridge_conjFactor_rows_s_pot_12_aux_c1_rcRows CU (2 * g.r₀) (g.r₀ / 2) PF PG (by positivity)
    (by positivity) a₁
  obtain ⟨Rq, hRq0, hRq⟩ := fan_weight_inv CU Ru (g.r₀ / 2) (by positivity) a₁
  obtain ⟨CE, hCE⟩ : ∃ CE : ℝ, CE =
      2 ^ a₁ * CU * (Pτ * ((Pτ + 1) * (2 ^ a₁ * CU * (Pτ ^ 2 + 1) + 1) ^ a₁) +
        ((Pτ + 1) * (2 ^ a₁ * CU * (Pτ ^ 2 + 1) + 1) ^ a₁)) *
      (2 ^ a₁ * CU * (Pτ * ((Pτ + 1) * (2 ^ a₁ * CU * (Pτ ^ 2 + 1) + 1) ^ a₁) +
        ((Pτ + 1) * (2 ^ a₁ * CU * (Pτ ^ 2 + 1) + 1) ^ a₁)) *
      (2 ^ a₁ * CU * PΩ * (2 ^ a₁ * CU * (|g.r₀| * Rq) *
        (((1 + (2 ^ a₁ * CU * (Pτ * ((Pτ + 1) * (2 ^ a₁ * CU * (Pτ ^ 2 + 1) + 1) ^ a₁)) +
          2 ^ a₁ * CU * ((Pτ + 1) * (2 ^ a₁ * CU * (Pτ ^ 2 + 1) + 1) ^ a₁)) * ((a₁ + 1) * Ccmp)) +
      1) *
      (2 ^ a₁ * CU *
        ((1 + (2 ^ a₁ * CU * (Pτ * ((Pτ + 1) * (2 ^ a₁ * CU * (Pτ ^ 2 + 1) + 1) ^ a₁)) +
          2 ^ a₁ * CU * ((Pτ + 1) * (2 ^ a₁ * CU * (Pτ ^ 2 + 1) + 1) ^ a₁)) * ((a₁ + 1) * Ccmp)) ^
      2 + 1) + 1) ^ a₁)) + Pcf) +
      (|(T.pl.base.N0 * g.r₀)⁻¹| *
        (2 ^ a₁ * CU * (2 ^ a₁ * CU * (2 ^ a₁ * CU * PΩ * (|g.r₀| * Rq)) * (|g.r₀| * Rq)) *
          ((1 + (2 ^ a₁ * CU * (Pτ * ((Pτ + 1) * (2 ^ a₁ * CU * (Pτ ^ 2 + 1) + 1) ^ a₁)) +
            2 ^ a₁ * CU * ((Pτ + 1) * (2 ^ a₁ * CU * (Pτ ^ 2 + 1) + 1) ^ a₁)) * ((a₁ + 1) * Ccmp)) *
      (((1 + (2 ^ a₁ * CU * (Pτ * ((Pτ + 1) * (2 ^ a₁ * CU * (Pτ ^ 2 + 1) + 1) ^ a₁)) +
        2 ^ a₁ * CU * ((Pτ + 1) * (2 ^ a₁ * CU * (Pτ ^ 2 + 1) + 1) ^ a₁)) * ((a₁ + 1) * Ccmp)) +
      1) *
      (2 ^ a₁ * CU *
        ((1 + (2 ^ a₁ * CU * (Pτ * ((Pτ + 1) * (2 ^ a₁ * CU * (Pτ ^ 2 + 1) + 1) ^ a₁)) +
          2 ^ a₁ * CU * ((Pτ + 1) * (2 ^ a₁ * CU * (Pτ ^ 2 + 1) + 1) ^ a₁)) * ((a₁ + 1) * Ccmp)) ^
      2 + 1) + 1) ^ a₁))))) := ⟨_, rfl⟩
  refine ⟨4 * CE / (T.pl.psi0 1 * T.pl.varpiS 0), ?_⟩
  intro i hi k hk t' ht'
  have hk1 : T.pl.t k < T.pl.t (k + 1) := hSF.t_strictMono (Nat.lt_succ_self k)
  have h12 : T.pl.t (k + 1) < T.pl.t (k + 2) := hSF.t_strictMono (by omega)
  have hT1T : T.pl.t (k + 1) < T.pl.Tstar := hSF.t_lt (k + 1)
  have hW : Kit.Weight.SubMult CU (fun i ↦ T.pl.Ufan 0 k i) := hU 0 k (Nat.zero_le k)
  have hW0 : 1 ≤ T.pl.Ufan 0 k 0 := by
    have h := hcur_eq 0 k 0 (Nat.zero_le k)
    have hs : T.pl.psi0 (0 + 1) * T.pl.varpiS 0 ^ 0 ≤ ∑ m ∈ Finset.Icc 0 k,
        T.pl.psi0 (m + 1) * T.pl.varpiS m ^ 0 :=
      Finset.single_le_sum (f := fun m ↦ T.pl.psi0 (m + 1) * T.pl.varpiS m ^ 0)
        (fun m _ ↦ by have := (hpos m).1; positivity) (Finset.mem_Icc.2 ⟨le_rfl, Nat.zero_le k⟩)
    rw [← h, pow_zero, mul_one] at hs
    exact le_of_mul_le_mul_left (by rw [mul_one]; exact hs) hψ1
  have hWmono : ∀ m, T.pl.Ufan 0 k m ≤ T.pl.Ufan 0 k (m + 1) := fun m ↦
    (le_mul_of_one_le_left (hW.pos m).le hϖ0).trans (hshift 0 0 k m le_rfl (Nat.zero_le k))
  obtain ⟨aₖ, haₖ, hsm, -⟩ := hsmooth k hk
  have hτC : ContDiffOn ℝ ∞ (T.pl.tauTilt 0) (Icc (max aₖ 0) (T.pl.t (k + 1))) :=
    (hsm 0 (Nat.zero_le k)).1.mono (Icc_subset_Icc (le_max_left _ _) le_rfl)
  have hOmC : ContDiffOn ℝ ∞ (T.pl.Omega 0) (Icc (max aₖ 0) (T.pl.t (k + 1))) :=
    (hsm 0 (Nat.zero_le k)).2.1.mono (Icc_subset_Icc (le_max_left _ _) le_rfl)
  have hτrow : ∀ i ≤ a₁, ∀ x ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)),
      |iteratedDerivWithin i (T.pl.tauTilt 0) (Ici 0) x| ≤ Pτ * T.pl.Ufan 0 k i := by
    intro i hi x hx
    refine (hCt i hi k hk x ⟨hx.1.le, hx.2⟩ (hx.2.trans hT1T)).trans ?_
    rw [← hcur_eq 0 k i (Nat.zero_le k)]
    have hU0 := (hW.pos i).le
    calc Ct * (T.pl.psi0 (0 + 1) * T.pl.Ufan 0 k i) ≤
          |Ct| * (T.pl.psi0 (0 + 1) * T.pl.Ufan 0 k i) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by have := hψ1; positivity)
      _ ≤ |Ct| * (1 * T.pl.Ufan 0 k i) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hψ1le hU0) (abs_nonneg _)
      _ = Pτ * T.pl.Ufan 0 k i := by rw [one_mul]
  have hOmrow : ∀ i ≤ a₁, ∀ x ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)),
      |iteratedDerivWithin i (T.pl.Omega 0) (Ici 0) x| ≤ PΩ * T.pl.Ufan 0 k i := by
    intro i hi x hx
    refine (hCs i hi k hk x ⟨hx.1.le, hx.2⟩ (hx.2.trans hT1T)).trans ?_
    have hU0 := (hW.pos i).le
    calc Cs * T.pl.sigmaFlat 0 * T.pl.Ufan 0 k i ≤ |Cs| * T.pl.sigmaFlat 0 * T.pl.Ufan 0 k i :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hσ0.le) hU0
      _ = PΩ * T.pl.Ufan 0 k i := by rw [hPΩ]
  have hcfCS : ContDiffOn ℝ ∞ (fun s ↦ T.conjFactor 0 s) (Icc (max aₖ 0) (T.pl.t (k + 1))) :=
    (hcfC k).mono (Icc_subset_Icc (le_max_right _ _) le_rfl)
  have hcfrow : ∀ a' b', T.pl.t k < a' → a' < b' → b' < T.pl.t (k + 1) →
      Kit.Weight.Bdd Pcf (fun i ↦ T.pl.Ufan 0 k i) a₁ (fun s ↦
        T.conjFactor 0 s * T.pl.Omega 0 s) (Icc a' b') :=
    fun a' b' h1 h2 h3 ↦ (hMc k hk a' b' h1 h2 h3).2
  obtain ⟨LsK, LvK, hLsK0, hLvK0, hvC, hvrow, hxcDot, hcmps⟩ := hlay k hk
  have hstage := fanBridge_errV_base_rows_s_cyl_1_aux_stageV T hB k a₁ (Ls := LsK) (Lv := LvK)
    (w := fun l s ↦ T.cwt l s • (if T.pl.tIn l ≤ s then T.pl.uL l s 0 else (0 : R2)))
      (PF := PF) (PG := PG)
    ⟨htpos k hk, h12, hxc (k + 1), (hcs k hk).1, (hcs k hk).2.1, hcore k, hW, hW0, hWmono,
      le_max_right _ _,
      max_lt haₖ (htpos k hk), hτC, abs_nonneg Ct, hτrow, hLsK0, hLvK0, hvC, hvrow,
        hxcDot, hCcmp0, hcmps,
      hc0 k hk, hN0, hOmC, hPΩ0, hOmrow, le_of_eq hPF.symm, le_of_eq hPG.symm, hRu0,
      fun a' b' hab u F G huC hFC hGC hδ hQ hu' hF hG ↦
        hRu _ hW hW0 a' b' hab u F G huC hFC hGC hδ hQ hu' hF hG,
      hRq0, fun a' b' hab u huC hδ hu ↦ hRq _ hW hW0 a' b' hab u huC hδ hu⟩
    hk1 hcfCS hcfrow (hEsm k hk) i hi t' ht'
  have hne1 : T.pl.psi0 1 ≠ 0 := hψ1.ne'
  have hne2 : T.pl.varpiS 0 ≠ 0 := hϖ1.ne'
  have key : ∀ X U : ℝ, 4 * X * U = 4 * X / (T.pl.psi0 1 * T.pl.varpiS 0) * T.pl.psi0 1 *
      T.pl.varpiS 0 * U := by
    intro X U; field_simp
  rw [hCE]
  exact hstage.trans (le_of_eq (key _ _))

/-- The base rows with the true strain smooth. -/
private theorem fanBridge_errV_base_rows_s_cyl_1_aux_shear0 (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (a₁ : ℕ)
    (hsmooth : ∀ k, 1 ≤ k → ∃ a < T.pl.t k, (∀ l, l ≤ k →
      ContDiffOn ℝ ∞ (T.pl.tauTilt l) (Icc a (T.pl.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (T.pl.Omega l) (Icc a (T.pl.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (T.pl.Agrad l) (Icc a (T.pl.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (fun x ↦ ‖T.pl.xiN l x‖) (Icc a (T.pl.t (k + 1)))) ∧
      ContDiffOn ℝ ∞ (T.pl.Strue k) (Icc a (T.pl.t (k + 1))))
    (htilt0 : ∃ C : ℝ, ∀ i ≤ a₁, ∀ k, 1 ≤ k → ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
      t' < T.pl.Tstar →
      |iteratedDerivWithin i (T.pl.tauTilt 0) (Ici 0) t'| ≤ C * ∑ m ∈ Finset.Icc 0 k,
          T.pl.psi0 (m + 1) * T.pl.varpiS m ^ i)
    (hϖ0 : 1 ≤ T.pl.varpiS 0) :
    ∃ C : ℝ, ∀ i ≤ a₁, ∀ k, 1 ≤ k → ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), t' < T.pl.Tstar →
      |iteratedDerivWithin i (T.pl.Omega 0) (Ici 0) t'| ≤
          C * T.pl.sigmaFlat 0 * T.pl.Ufan 0 k i := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  obtain ⟨_, _, hpos, -, -, ⟨CU, hU⟩, hcur_eq, -, hshift, -, -, -⟩ :=
    SolutionConstruction.fan_currency NStar T.pl hT.toCore
  have ht0 : T.pl.t 0 = 0 := hSF.t_zero
  have htpos : ∀ k, 1 ≤ k → 0 < T.pl.t k := fun k hk ↦ by
    have := hSF.t_strictMono (show 0 < k by omega); rwa [ht0] at this
  have hψ1 : 0 < T.pl.psi0 1 := (hpos 0).1
  have hσ0 : 0 < T.pl.sigmaFlat 0 := (hpos 0).2.2
  obtain ⟨Ct, hCt⟩ := htilt0
  set Pτ : ℝ := |Ct| * T.pl.psi0 1 with hPτ
  have hPτ0 : 0 ≤ Pτ := by positivity
  set cτ : ℝ := (Pτ + 1) * (2 ^ a₁ * CU * (Pτ ^ 2 + 1) + 1) ^ a₁
  set Q : ℝ := 3.3 * Real.sqrt (κc * T.pl.base.A0)
  set R : ℝ := max Q (|κc * T.pl.base.A0| * (Pτ * cτ))
  refine ⟨R / T.pl.sigmaFlat 0, ?_⟩
  intro i hi k hk t' ht' _
  have hk1 : T.pl.t k < T.pl.t (k + 1) := hSF.t_strictMono (Nat.lt_succ_self k)
  have hT1T : T.pl.t (k + 1) < T.pl.Tstar := hSF.t_lt (k + 1)
  have hW : Kit.Weight.SubMult CU (fun i ↦ T.pl.Ufan 0 k i) := hU 0 k (Nat.zero_le k)
  have hWpos : ∀ m, 0 < T.pl.Ufan 0 k m := hW.pos
  have hW0 : 1 ≤ T.pl.Ufan 0 k 0 := by
    have h := hcur_eq 0 k 0 (Nat.zero_le k)
    have hs : T.pl.psi0 (0 + 1) * T.pl.varpiS 0 ^ 0 ≤ ∑ m ∈ Finset.Icc 0 k,
        T.pl.psi0 (m + 1) * T.pl.varpiS m ^ 0 :=
      Finset.single_le_sum (f := fun m ↦ T.pl.psi0 (m + 1) * T.pl.varpiS m ^ 0)
        (fun m _ ↦ by have := (hpos m).1; positivity) (Finset.mem_Icc.2 ⟨le_rfl, Nat.zero_le k⟩)
    rw [← h, pow_zero, mul_one] at hs
    exact le_of_mul_le_mul_left (by rw [mul_one]; exact hs) hψ1
  have hWmono : ∀ m, T.pl.Ufan 0 k m ≤ T.pl.Ufan 0 k (m + 1) := fun m ↦
    (le_mul_of_one_le_left (hW.pos m).le hϖ0).trans (hshift 0 0 k m le_rfl (Nat.zero_le k))
  obtain ⟨aₖ, haₖ, hsm, -⟩ := hsmooth k hk
  set aS : ℝ := max aₖ 0
  have haS0 : 0 ≤ aS := le_max_right _ _
  have haSk : aS < T.pl.t k := max_lt haₖ (htpos k hk)
  have hτC : ContDiffOn ℝ ∞ (T.pl.tauTilt 0) (Icc aS (T.pl.t (k + 1))) :=
    (hsm 0 (Nat.zero_le k)).1.mono (Icc_subset_Icc (le_max_left _ _) le_rfl)
  have hOmC : ContDiffOn ℝ ∞ (T.pl.Omega 0) (Icc aS (T.pl.t (k + 1))) :=
    (hsm 0 (Nat.zero_le k)).2.1.mono (Icc_subset_Icc (le_max_left _ _) le_rfl)
  obtain ⟨hD', hrun⟩ := hT.run k hk
  have hψC : ContDiffOn ℝ ∞ T.pl.ψ (Icc 0 (T.pl.t (k + 1))) := hrun.smooth
  have hτrow : ∀ i ≤ a₁, ∀ x ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)),
      |iteratedDerivWithin i (T.pl.tauTilt 0) (Ici 0) x| ≤ Pτ * T.pl.Ufan 0 k i := by
    intro i hi x hx
    refine (hCt i hi k hk x ⟨hx.1.le, hx.2⟩ (hx.2.trans hT1T)).trans ?_
    rw [← hcur_eq 0 k i (Nat.zero_le k), hPτ]
    have hU0 := (hW.pos i).le
    calc Ct * (T.pl.psi0 (0 + 1) * T.pl.Ufan 0 k i) ≤
          |Ct| * (T.pl.psi0 (0 + 1) * T.pl.Ufan 0 k i) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by have := hψ1; positivity)
      _ = |Ct| * T.pl.psi0 1 * T.pl.Ufan 0 k i := by ring
  have hξn : ∀ s, ‖T.pl.xiN 0 s‖ = 1 := fun s ↦ by
    simp only [Tower.TowerData.xiN, ↓reduceIte];
        exact TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
  have hsinEq : ∀ s, Real.sin (T.pl.ψ s) = Real.sin (T.pl.tauTilt 0 s) := by
    intro s
    have hne : T.pl.xiN 0 s ≠ 0 := fun h0 ↦ by
      have h1 := hξn s; rw [h0, norm_zero] at h1; exact zero_ne_one h1
    have h := (fan_frame T.pl 0 0 s hne hne 0).1
    rw [unitVec, hξn s, div_one, one_smul] at h
    have h0 := congrArg (fun v : R2 ↦ v 0) h
    simp [Tower.TowerData.xiN, frameE2, e] at h0
    linarith
  have hOmDer : ∀ s ∈ Ioo (0 : ℝ) (T.pl.t (k + 1)),
      HasDerivAt (T.pl.Omega 0) (κc * T.pl.base.A0 * Real.sin (T.pl.tauTilt 0 s)) s := by
    intro s hs
    have hfun : T.pl.Omega 0 = fun u ↦ κc * T.pl.base.A0 * ∫ τ in (0 : ℝ)..u,
        Real.sin (T.pl.ψ τ) := by
      rfl
    rw [hfun, ← hsinEq s]
    have hc : ContinuousOn (fun τ ↦ Real.sin (T.pl.ψ τ)) (Icc 0 (T.pl.t (k + 1))) :=
      Real.continuous_sin.comp_continuousOn hψC.continuousOn
    have hint : IntervalIntegrable (fun τ ↦ Real.sin (T.pl.ψ τ)) volume 0 s :=
      (hc.mono (Icc_subset_Icc le_rfl hs.2.le)).intervalIntegrable_of_Icc hs.1.le
    have hca : ContinuousAt (fun τ ↦ Real.sin (T.pl.ψ τ)) s :=
      hc.continuousAt (Icc_mem_nhds hs.1 hs.2)
    exact (intervalIntegral.integral_hasDerivAt_right hint
      ((hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs) hca).const_mul _
  have hL0 : ∀ s ∈ Icc 0 (T.pl.t (k + 1)), |T.pl.Omega 0 s| ≤ Q := by
    intro s hs
    have h := (hT.state (k + 1) (by omega)).1.abs_Om0_le s hs
    have : T.pl.Omega 0 s = T.pl.Om0 s := by simp [Tower.TowerData.Omega]
    rw [this]; exact h
  have hQ0 : 0 ≤ Q := by positivity
  have hR0 : 0 ≤ R := hQ0.trans (le_max_left _ _)
  have hJ : ∀ a' b', T.pl.t k < a' → a' < b' → b' < T.pl.t (k + 1) →
      Kit.Weight.Bdd R (fun i ↦ T.pl.Ufan 0 k i) (a₁ + 1) (T.pl.Omega 0) (Icc a' b') := by
    intro a' b' hka hab hbk
    have hJsubS : Icc a' b' ⊆ Icc aS (T.pl.t (k + 1)) :=
      Icc_subset_Icc (haSk.le.trans hka.le) hbk.le
    have hJo : ∀ s ∈ Icc a' b', s ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)) := fun s hs ↦
      ⟨lt_of_lt_of_le hka hs.1, lt_of_le_of_lt hs.2 hbk⟩
    have hJ0 : ∀ s ∈ Icc a' b', s ∈ Ioo (0 : ℝ) (T.pl.t (k + 1)) := fun s hs ↦
      ⟨(htpos k hk).trans (hJo s hs).1, (hJo s hs).2⟩
    have top : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ ∞ f (Icc a' b') → ContDiffOn ℝ (a₁ : ℕ∞) f (Icc a' b') :=
      fun h ↦ h.of_le (by exact_mod_cast le_top)
    have hτJ : Kit.Weight.Bdd Pτ (fun i ↦ T.pl.Ufan 0 k i) a₁ (T.pl.tauTilt 0) (Icc a' b') :=
      fan_kit_aux_read hτC haS0 (haSk.trans hka) hab hbk (fun i hi x hx ↦ hτrow i hi x (hJo x hx))
    obtain ⟨hsinτ, -⟩ := fan_kit_aux_sincos hab hW hW0 (hτC.mono hJsubS) hPτ0 a₁ hτJ
    have hsinC : ContDiffOn ℝ ∞ (fun s ↦ Real.sin (T.pl.tauTilt 0 s)) (Icc a' b') :=
      Real.contDiff_sin.comp_contDiffOn (hτC.mono hJsubS)
    have hrate := Kit.Weight.Bdd.const_mul hab (κc * T.pl.base.A0) (top hsinC) hsinτ
    have hrate' : Kit.Weight.Bdd R (fun i ↦ T.pl.Ufan 0 k (i + 1)) a₁ (fun s ↦
        κc * T.pl.base.A0 * Real.sin (T.pl.tauTilt 0 s))
        (Icc a' b') := by
      refine fanBridge_conjFactor_rows_s_pot_12_aux_c1_bddShift (fun m hm x hx ↦
          (hrate m hm x hx).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (hWpos m).le)) hR0 hWmono
    have hder : ∀ s ∈ Icc a' b',
        HasDerivWithinAt (T.pl.Omega 0) (κc * T.pl.base.A0 * Real.sin (T.pl.tauTilt 0 s))
        (Icc a' b') s :=
      fun s hs ↦ (hOmDer s (hJ0 s hs)).hasDerivWithinAt
    exact Kit.Weight.Bdd.of_deriv hab hder hrate' (fun s hs ↦
        (hL0 s ⟨(hJ0 s hs).1.le, (hJ0 s hs).2.le⟩).trans
      ((le_max_left _ _).trans (le_mul_of_one_le_right hR0 hW0)))
  have hg := fan_kit_aux_glue (i := i) haS0 haSk hk1 hOmC
    (fun a' b' hka hab hbk x hx ↦ hJ a' b' hka hab hbk i (hi.trans (Nat.le_succ _)) x hx) t' ht'
  refine hg.trans (le_of_eq ?_)
  field_simp

/-- The base velocity error rows: the base site velocity gradient error is smooth and its time
derivatives are at most `C ψ₀(1) varpiS 0 Ufan`. -/
theorem fanBridge_errV_base_rows (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts) (hKc : Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (hNcutR : ∀ β : ℝ, 0 < β →
      Classical.choose (Layer.layer_cut_jointSmooth_ring g K hK Pr β (Cr β) χ₀ hχ) ≤ NStar β)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (n a : ℕ) (ha : a ≤ n) (hsites : LayersStructGaugeRing Cr Cg K hK χ₀ hχ T n)
    (hfan : FanBoundsR T a)
    (hxc : ∀ k, ContDiffOn ℝ ∞ T.xc (Icc 0 (T.pl.t (k + 1))))
    (hnode : ∀ k i : ℕ, i ≤ k → ContDiffOn ℝ ∞ (T.node i) (Icc (T.pl.tIn i) (T.pl.t (k + 1))))
    (a₁ : ℕ) (ha₁ : a₁ ≤ a + 1)
    (htilt0' : ∃ C : ℝ, ∀ i ≤ a₁, ∀ k, 1 ≤ k → ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
      t' < T.pl.Tstar →
      |iteratedDerivWithin i (T.pl.tauTilt 0) (Ici 0) t'| ≤ C * ∑ m ∈ Finset.Icc 0 k,
          T.pl.psi0 (m + 1) * T.pl.varpiS m ^ i)
    (hconj : ∃ Mc : ℝ, 0 ≤ Mc ∧ ∀ k, 1 ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
          b' < T.pl.t (k + 1) →
        ContDiffOn ℝ ∞ (T.conjFactor 0) (Icc a' b') ∧
        ContDiffOn ℝ ∞ (fun s ↦ T.conjFactor 0 s * T.pl.Omega 0 s) (Icc a' b') ∧
        Kit.Weight.Bdd Mc (fun i ↦ T.pl.Ufan 0 k i) a₁ (T.conjFactor 0) (Icc a' b') ∧
        Kit.Weight.Bdd (Mc * T.pl.sigmaFlat 0) (fun i ↦ T.pl.Ufan 0 k i) a₁
          (fun s ↦ T.conjFactor 0 s * T.pl.Omega 0 s) (Icc a' b')) :
    (∀ k, 1 ≤ k → ContDiffOn ℝ ∞
      (fun s ↦ Reg.siteD T.pl 0 s - (T.conjFactor 0 s * T.pl.Omega 0 s) •
          Layer.shearCLM (T.pl.xi 0 s))
          (Icc 0 (T.pl.t (k + 1)))) ∧
    ∃ C : ℝ, ∀ i ≤ a₁, ∀ k, 1 ≤ k → ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
      ‖iteratedDerivWithin i (fun s ↦
          Reg.siteD T.pl 0 s - (T.conjFactor 0 s * T.pl.Omega 0 s) • Layer.shearCLM (T.pl.xi 0 s))
          (Ici 0) t'‖ ≤
        C * T.pl.psi0 1 * T.pl.varpiS 0 * T.pl.Ufan 0 k i := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have ht0 : T.pl.t 0 = 0 := hSF.t_zero
  obtain ⟨hN0D, hϖ0⟩ := fanBridge_errG_base_rows_s_for_2_aux_numerics NStar Cr Cg K hK χ₀ hχ η
      T hT hNreg hCrle
  have hψ1le : T.pl.psi0 1 ≤ 1 :=
    (fanBridge_psi0_le_one NStar Cr Cg K hK χ₀ hχ η T hT 0).trans (by norm_num)
  have hlcut : ∀ l, 1 ≤ l → ∀ k₂, 2 ≤ k₂ → l ≤ k₂ → ∀ c : Fin 2,
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.pl.tIn l ≤ z.1 then T.pl.uL l z.1 z.2 c else 0)
        (Iic (T.pl.t k₂) ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) := fun l hl k₂ hk₂ hlk ↦
    (fanBridge_layer_cut NStar Cr Cg thr4 Kc hKc hNring hCg K hK χ₀ hχ η hNcutR T
      hT hΘ l hl k₂ hk₂ hlk).2.2
  have hshear0 := fanBridge_errV_base_rows_s_cyl_1_aux_shear0 NStar Cr Cg K hK χ₀ hχ η T hT a₁
      hfan.smooth htilt0' hϖ0
  have hconj' : ∃ Mc : ℝ, 0 ≤ Mc ∧ ∀ k, 1 ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ContDiffOn ℝ ∞ (fun s ↦ T.conjFactor 0 s * T.pl.Omega 0 s) (Icc a' b') ∧
      Kit.Weight.Bdd (Mc * T.pl.sigmaFlat 0) (fun i ↦ T.pl.Ufan 0 k i) a₁ (fun s ↦
        T.conjFactor 0 s * T.pl.Omega 0 s)
        (Icc a' b') := by
    obtain ⟨Mc, hMc0, hMc⟩ := hconj
    exact ⟨Mc, hMc0, fun k hk a' b' h1 h2 h3 ↦
        ⟨(hMc k hk a' b' h1 h2 h3).2.1, (hMc k hk a' b' h1 h2 h3).2.2.2⟩⟩
  have hnode0 : ∀ k, ContDiffOn ℝ ∞ (T.node 0) (Icc 0 (T.pl.t (k + 1))) := fun k ↦ by
    have h := hnode k 0 (Nat.zero_le k)
    have : T.pl.tIn 0 = 0 := by change T.pl.t (0 - 1) = 0; simpa using ht0
    rwa [this] at h
  exact fanBridge_errV_base_rows_s_cyl_1_aux_mainV NStar Cr Cg K hK χ₀ hχ η T hT n a₁ (by omega)
      hsites hfan.smooth hxc
    hnode0 hψ1le hlcut htilt0' hshear0 hconj'
    (fun Kc' hKc' Ls Lv Ls' Lv' hLs hLv hLs' hLv' ↦
      fanBridge_errG_base_rows_s_for_2_aux_cmp NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle n Kc' hKc'
      Ls Lv Ls' Lv' hLs hLv hLs' hLv')
    hΘ.core0 hN0D hϖ0

end SolutionConstruction
end Ring
end EulerBlowup
