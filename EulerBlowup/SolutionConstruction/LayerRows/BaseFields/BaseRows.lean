/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic

public import EulerBlowup.SolutionConstruction.LayerRows.FanRows
import Core.Calculus.IteratedDeriv
import PDE.Spaces.Sobolev.Approximation.Density.UpToBoundary.Translation

/-!
# Time rows of the base layer

Time rows of the cut-off fields of the base layer (`timeReg_succ_base_ring`): every time derivative
of the cut-off base swirl, vorticity and velocity is bounded. The base fields are written through
profiles that are periodic in the phase parameter and satisfy `ShapeHyp`
(`timeReg_zero_base_ring_s_pot_3_aux_GUω`), and a template bounds the time derivatives of
`f(s) R(φ(s))` along the parameter path (`timeReg_zero_base_ring_s_cyl_8_aux_template`). We also
identify the velocity gradient error of a layer at its node
(`timeReg_layer_ring_s_pot_12_aux_siteIdent`).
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
open PDE

variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {b : Tower.RingBaseParams g}

/-- The phase `N₀ (⟨e₂(b₀), x⟩ + b₁)` and the envelope `f(x / ℓ₀)` are smooth in parameters and
point. -/
private theorem timeReg_zero_base_ring_s_pot_3_aux_pieces (Pr : Profiles) (N₀ ℓ₀ : ℝ) :
    ContDiff ℝ ∞ (fun q : R2 × R2 ↦ N₀ * (inner ℝ (frameE2 (q.1 0)) q.2 + q.1 1)) ∧
    ContDiff ℝ ∞ (fun q : R2 × R2 ↦ Pr.f (ℓ₀⁻¹ • q.2)) := by
  have hfrE : ContDiff ℝ ∞ (fun ψ : ℝ ↦ frameE2 ψ) := by
    unfold frameE2
    exact (Real.contDiff_sin.neg.smul contDiff_const).add (Real.contDiff_cos.smul contDiff_const)
  have hb0 : ContDiff ℝ ∞ (fun q : R2 × R2 ↦ q.1 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.comp contDiff_fst
  have hb1 : ContDiff ℝ ∞ (fun q : R2 × R2 ↦ q.1 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.comp contDiff_fst
  have hfr : ContDiff ℝ ∞ (fun q : R2 × R2 ↦ frameE2 (q.1 0)) := hfrE.comp hb0
  have hin : ContDiff ℝ ∞ (fun q : R2 × R2 ↦ inner ℝ (frameE2 (q.1 0)) q.2) :=
    hfr.inner ℝ contDiff_snd
  exact ⟨contDiff_const.mul (hin.add hb1),
    (Pr.hf.smooth.smooth.of_le (by exact_mod_cast le_top)).comp
      ((contDiff_const (c := ℓ₀⁻¹)).smul contDiff_snd)⟩

/-- Shifting the phase parameter by `n 2π / N₀` shifts the phase by `2π n`. -/
private theorem timeReg_zero_base_ring_s_pot_3_aux_shifts (N₀ : ℝ) (hN : N₀ ≠ 0)
    (n : ℤ) (b' x : R2) :
    frameE2 ((b' + ((n : ℝ) * (2 * π)) • e 0) 0) = frameE2 (b' 0) ∧
    (b' + ((n : ℝ) * (2 * π)) • e 0) 1 = b' 1 ∧
    (b' + ((n : ℝ) * (2 * π / N₀)) • e 1) 0 = b' 0 ∧
    N₀ * (inner ℝ (frameE2 (b' 0)) x + (b' + ((n : ℝ) * (2 * π / N₀)) • e 1) 1) =
      N₀ * (inner ℝ (frameE2 (b' 0)) x + b' 1) + n * (2 * π) := by
  refine ⟨?_, by simp [e], by simp [e], ?_⟩
  · have : (b' + ((n : ℝ) * (2 * π)) • e 0) 0 = b' 0 + n * (2 * π) := by simp [e]
    rw [this]; unfold frameE2
    rw [Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
  · have : (b' + ((n : ℝ) * (2 * π / N₀)) • e 1) 1 = b' 1 + n * (2 * π / N₀) := by simp [e]
    rw [this]; field_simp; ring

/-- The base envelope vanishes for `|x| > ℓ₀`. -/
theorem timeReg_zero_base_ring_s_pot_3_aux_fzero (Pr : Profiles) (ℓ₀ : ℝ) (hℓ : 0 < ℓ₀) (x : R2)
    (hx : ℓ₀ < ‖x‖) :
    Pr.f (ℓ₀⁻¹ • x) = 0 := by
  have h1 : ℓ₀⁻¹ • x ∉ tsupport Pr.f := by
    intro hm
    have h2 := Pr.hf.smooth.support_subset hm
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hℓ.le)] at h2
    rw [inv_mul_lt_iff₀ hℓ, mul_one] at h2
    linarith
  exact image_eq_zero_of_notMem_tsupport h1

/-- A base profile `φ(N₀ (⟨e₂(b'₀), x⟩ + b'₁)) f(x / ℓ₀)` with `φ` smooth and `2π`-periodic is
smooth, periodic in the phase parameter `b'` and vanishes for `|x| > ℓ₀`. The swirl profile takes
`φ = sin`, the stream profile `φ = cos`. -/
private theorem timeReg_zero_base_ring_s_pot_3_aux_profile (Pr : Profiles) (N₀ ℓ₀ : ℝ)
    (hN : N₀ ≠ 0) (hℓ : 0 < ℓ₀) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hper : ∀ (y : ℝ) (n : ℤ), φ (y + n * (2 * π)) = φ y) :
    ContDiff ℝ ∞ (fun q : R2 × R2 ↦
      φ (N₀ * (inner ℝ (frameE2 (q.1 0)) q.2 + q.1 1)) * Pr.f (ℓ₀⁻¹ • q.2)) ∧
    (∀ (n : ℤ) (b' x : R2), φ
      (N₀ * (inner ℝ (frameE2 ((b' + ((n : ℝ) * (2 * π)) • e 0) 0)) x +
        (b' + ((n : ℝ) * (2 * π)) • e 0) 1)) *
        Pr.f (ℓ₀⁻¹ • x) = φ (N₀ * (inner ℝ (frameE2 (b' 0)) x + b' 1)) * Pr.f (ℓ₀⁻¹ • x)) ∧
    (∀ (n : ℤ) (b' x : R2), φ
      (N₀ * (inner ℝ (frameE2 ((b' + ((n : ℝ) * (2 * π / N₀)) • e 1) 0)) x +
        (b' + ((n : ℝ) * (2 * π / N₀)) • e 1) 1)) * Pr.f (ℓ₀⁻¹ • x) =
          φ (N₀ * (inner ℝ (frameE2 (b' 0)) x + b' 1)) * Pr.f (ℓ₀⁻¹ • x)) ∧
    (∀ (b' x : R2), ℓ₀ < ‖x‖ →
      φ (N₀ * (inner ℝ (frameE2 (b' 0)) x + b' 1)) * Pr.f (ℓ₀⁻¹ • x) = 0) := by
  obtain ⟨hph, hf⟩ := timeReg_zero_base_ring_s_pot_3_aux_pieces Pr N₀ ℓ₀
  refine ⟨(hφ.comp hph).mul hf, fun n b' x ↦ ?_, fun n b' x ↦ ?_, fun b' x hx ↦ by
    rw [timeReg_zero_base_ring_s_pot_3_aux_fzero Pr ℓ₀ hℓ x hx, mul_zero]⟩
  · obtain ⟨h1, h2, -, -⟩ := timeReg_zero_base_ring_s_pot_3_aux_shifts N₀ hN n b' x
    rw [h1, h2]
  · obtain ⟨-, -, h3, h4⟩ := timeReg_zero_base_ring_s_pot_3_aux_shifts N₀ hN n b' x
    rw [h3, h4, hper]

/-- The base layer swirl at time `τ` is `Θ₀` times the base swirl profile at the parameters
`(ψ, c₀ - ⟨e₂, x_c⟩)` and the point `x + x_c`. -/
private theorem timeReg_zero_base_ring_s_pot_3_aux_θ_ident {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    {Cn : ℝ → ℝ} {b : RingBaseParams g}
    (T : Tower.TowerData g κc Pr) (hB : T.BaseOKRing Cn b) (τ : ℝ) (hτ : 0 ≤ τ) (x : R2) :
    T.pl.θL 0 τ x = T.pl.base.Theta0 *
      (Real.sin (T.pl.base.N0 *
        (inner ℝ
          (frameE2 (((T.pl.ψ τ) • e 0 +
            (T.basePhaseOff τ - inner ℝ (frameE2 (T.pl.ψ τ)) (T.xc τ)) • e 1 : R2) 0))
          (x + T.xc τ) + ((T.pl.ψ τ) • e 0 +
            (T.basePhaseOff τ - inner ℝ (frameE2 (T.pl.ψ τ)) (T.xc τ)) • e 1 : R2) 1)) *
        Pr.f (b.ell0⁻¹ • (x + T.xc τ))) := by
  have h := (hB.layer0 τ hτ).1 (x + T.xc τ)
  simp only [add_sub_cancel_right] at h
  have hxi : T.pl.xiN 0 τ = frameE2 (T.pl.ψ τ) := by
    unfold Tower.TowerData.xiN; rw [ite_eq_left rfl]
  have e0 :
      (((T.pl.ψ τ) • e 0 + (T.basePhaseOff τ - inner ℝ (frameE2 (T.pl.ψ τ)) (T.xc τ)) • e 1 : R2)
        0) = T.pl.ψ τ := by simp [e]
  have e1 :
      (((T.pl.ψ τ) • e 0 + (T.basePhaseOff τ -
        inner ℝ (frameE2 (T.pl.ψ τ)) (T.xc τ)) • e 1 : R2) 1) =
      T.basePhaseOff τ - inner ℝ (frameE2 (T.pl.ψ τ)) (T.xc τ) := by simp [e]
  rw [e0, e1, h, hxi, inner_add_right]
  ring_nf

/-- The base stream function in terms of the base stream profile. -/
private theorem timeReg_zero_base_ring_s_pot_3_aux_Ψ_ident {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T : Tower.TowerData g κc Pr) (b : RingBaseParams g) (τ : ℝ) (y : R2) :
    T.pl.Om0 τ / T.pl.base.N0 ^ 2 * g.r₀ *
        Real.cos (T.pl.base.N0 * (inner ℝ (T.pl.xiN 0 τ) (y - T.xc τ) + T.basePhaseOff τ)) *
          Pr.f (b.ell0⁻¹ • y) =
      T.pl.Om0 τ / T.pl.base.N0 ^ 2 * g.r₀ *
        (Real.cos (T.pl.base.N0 *
          (inner ℝ
            (frameE2 (((T.pl.ψ τ) • e 0 +
              (T.basePhaseOff τ - inner ℝ (frameE2 (T.pl.ψ τ)) (T.xc τ)) • e 1 : R2) 0)) y +
            ((T.pl.ψ τ) • e 0 + (T.basePhaseOff τ - inner ℝ (frameE2 (T.pl.ψ τ)) (T.xc τ)) •
              e 1 : R2) 1)) * Pr.f (b.ell0⁻¹ • y)) := by
  have hxi : T.pl.xiN 0 τ = frameE2 (T.pl.ψ τ) := by
    unfold Tower.TowerData.xiN; rw [ite_eq_left rfl]
  have e0 :
      (((T.pl.ψ τ) • e 0 + (T.basePhaseOff τ - inner ℝ (frameE2 (T.pl.ψ τ)) (T.xc τ)) • e 1 : R2)
        0) = T.pl.ψ τ := by simp [e]
  have e1 :
      (((T.pl.ψ τ) • e 0 + (T.basePhaseOff τ -
        inner ℝ (frameE2 (T.pl.ψ τ)) (T.xc τ)) • e 1 : R2) 1) =
      T.basePhaseOff τ - inner ℝ (frameE2 (T.pl.ψ τ)) (T.xc τ) := by simp [e]
  rw [e0, e1, hxi, inner_sub_right]
  ring_nf

/-- Partials of a profile in the point inherit smoothness, the support condition and periodicity. -/
private theorem timeReg_zero_base_ring_s_pot_3_aux_pdShape (G : R2 × R2 → ℝ)
    (hG : ContDiff ℝ ∞ G) (ℓ₀ : ℝ)
    (hz : ∀ (b' x : R2), ℓ₀ < ‖x‖ → G (b', x) = 0) (j : Fin 2) :
    ContDiff ℝ ∞ (fun q : R2 × R2 ↦ pd j (fun y ↦ G (q.1, y)) q.2) ∧
    (∀ (b' x : R2), ℓ₀ < ‖x‖ → pd j (fun y ↦ G (b', y)) x = 0) ∧
    (∀ (v b' x : R2), (∀ b'' x', G (b'' + v, x') = G (b'', x')) → pd j (fun y ↦ G (b' + v, y)) x =
      pd j (fun y ↦ G (b', y)) x) := by
  refine ⟨?_, fun b' x hx ↦ ?_, fun v b' x hper ↦ ?_⟩
  · have hunc : ContDiff ℝ ∞ (Function.uncurry fun (q : R2 × R2) (y : R2) ↦ G (q.1, y)) :=
      hG.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
    have h := hunc.fderiv (m := ∞) (contDiff_snd (E := R2) (F := R2) (n := ∞))
        (le_of_eq (by norm_cast))
    exact h.clm_apply contDiff_const
  · have hopen : IsOpen {y : R2 | ℓ₀ < ‖y‖} := isOpen_lt continuous_const continuous_norm
    have hev : (fun y ↦ G (b', y)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hx) fun y hy ↦ hz b' y hy
    change fderiv ℝ (fun y ↦ G (b', y)) x (e j) = 0
    rw [hev.fderiv_eq]; simp
  · have : (fun y ↦ G (b' + v, y)) = fun y ↦ G (b', y) := funext fun y ↦ hper b' y
    rw [this]

/-- `H / r` inherits smoothness and the support condition of `H`. -/
private theorem timeReg_zero_base_ring_s_pot_3_aux_weightShape (r₀ ℓ₀ : ℝ) (hℓr : ℓ₀ < r₀)
    (H : R2 × R2 → ℝ)
    (hH : ContDiff ℝ ∞ H)
    (hz : ∀ (b' x : R2), ℓ₀ < ‖x‖ → H (b', x) = 0) :
    ContDiff ℝ ∞ (fun q : R2 × R2 ↦ (Ring3D.rr r₀ q.2)⁻¹ * H q) ∧
    (∀ (b' x : R2), ℓ₀ < ‖x‖ → (Ring3D.rr r₀ x)⁻¹ * H (b', x) = 0) := by
  refine ⟨contDiff_iff_contDiffAt.2 fun q ↦ ?_, fun b' x hx ↦ by rw [hz b' x hx, mul_zero]⟩
  by_cases hq : 0 < r₀ + q.2 1
  · have hw : ContDiffAt ℝ ∞ (fun q : R2 × R2 ↦ (Ring3D.rr r₀ q.2)⁻¹) q := by
      have h1 : ContDiff ℝ ∞ (fun q : R2 × R2 ↦ Ring3D.rr r₀ q.2) := by
        unfold Ring3D.rr
        exact contDiff_const.add
            ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.comp contDiff_snd)
      exact h1.contDiffAt.inv (by change Ring3D.rr r₀ q.2 ≠ 0; unfold Ring3D.rr; exact hq.ne')
    exact hw.mul hH.contDiffAt
  · have hy : ℓ₀ < ‖q.2‖ := by
      have h1 : |q.2 1| ≤ ‖q.2‖ := abs_apply_le_norm q.2 1
      have : r₀ ≤ |q.2 1| := by rw [abs_eq_max_neg]; exact le_max_of_le_right (by linarith)
      linarith
    have hopen : IsOpen {q : R2 × R2 | ℓ₀ < ‖q.2‖} :=
      isOpen_lt continuous_const (continuous_norm.comp continuous_snd)
    have hev : (fun q : R2 × R2 ↦ (Ring3D.rr r₀ q.2)⁻¹ * H q) =ᶠ[𝓝 q] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hy) fun q' hq' ↦ by grind
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- The rotated gradient and `Lop` commute with constant factors. -/
private theorem timeReg_zero_base_ring_s_pot_3_aux_ops_const_mul (r₀ c : ℝ) (G : R2 → ℝ)
    (hG : ContDiff ℝ ∞ G) (y : R2) :
    perpGrad (fun y' ↦ c * G y') y = c • perpGrad G y ∧ Ring3D.Lop r₀ (fun y' ↦ c * G y') y =
      c * Ring3D.Lop r₀ G y := by
  have hpd : ∀ j, ContDiff ℝ ∞ (pd j G) := fun j ↦ contDiff_top_partialDeriv (i := j) hG
  have h1 : ∀ j, (fun y' ↦ pd j (fun y'' ↦ c * G y'') y') = fun y' ↦ c * pd j G y' :=
    fun j ↦ funext fun y' ↦ pd_const_mul c G j y'
  have hpd1 : ∀ j y', pd j (fun y'' ↦ c * G y'') y' = c * pd j G y' := fun j y' ↦ congrFun (h1 j) y'
  constructor
  · unfold perpGrad; rw [hpd1, hpd1, smul_add, smul_smul, smul_smul]; ring_nf
  · unfold Ring3D.Lop
    have e11 : pd 1 (pd 1 fun y' ↦ c * G y') y = c * pd 1 (pd 1 G) y := by
      change pd 1 (fun y' ↦ pd 1 (fun y'' ↦ c * G y'') y') y = _
      rw [h1 1]; exact pd_const_mul c (pd 1 G) 1 y
    have e00 : pd 0 (pd 0 fun y' ↦ c * G y') y = c * pd 0 (pd 0 G) y := by
      change pd 0 (fun y' ↦ pd 0 (fun y'' ↦ c * G y'') y') y = _
      rw [h1 0]; exact pd_const_mul c (pd 0 G) 0 y
    rw [e11, e00, hpd1]
    ring

/-- The base velocity and vorticity in terms of the base velocity and vorticity profiles. -/
private theorem timeReg_zero_base_ring_s_pot_3_aux_uω_ident {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    {Cn : ℝ → ℝ} {b : RingBaseParams g}
    (T : Tower.TowerData g κc Pr) (hB : T.BaseOKRing Cn b) (τ : ℝ) (hτ : 0 ≤ τ) (x : R2) :
    let bτ : R2 := (T.pl.ψ τ) • e 0 +
      (T.basePhaseOff τ - inner ℝ (frameE2 (T.pl.ψ τ)) (T.xc τ)) • e 1
    let GΨ : R2 × R2 → ℝ := fun q ↦
      Real.cos (T.pl.base.N0 * (inner ℝ (frameE2 (q.1 0)) q.2 + q.1 1)) * Pr.f (b.ell0⁻¹ • q.2)
    (T.pl.uL 0 τ x = (T.pl.Om0 τ / T.pl.base.N0 ^ 2) •
        (g.r₀ • (-((Ring3D.rr g.r₀ (x + T.xc τ))⁻¹) •
          perpGrad (fun y ↦ GΨ (bτ, y)) (x + T.xc τ)))) ∧
    (T.pl.omL 0 τ x = (T.pl.Om0 τ / T.pl.base.N0 ^ 2) *
        (g.r₀ * (-((Ring3D.rr g.r₀ (x + T.xc τ))⁻¹) *
          Ring3D.Lop g.r₀ (fun y ↦ GΨ (bτ, y)) (x + T.xc τ)))) := by
  intro bτ GΨ
  obtain ⟨-, hu, hω⟩ := hB.layer0 τ hτ
  have hu' := hu (x + T.xc τ)
  have hω' := hω (x + T.xc τ)
  simp only [add_sub_cancel_right] at hu' hω'
  have hΨ : (fun y ↦ T.pl.Om0 τ / T.pl.base.N0 ^ 2 * g.r₀ *
      Real.cos (T.pl.base.N0 * (inner ℝ (T.pl.xiN 0 τ) (y - T.xc τ) + T.basePhaseOff τ)) *
        Pr.f (b.ell0⁻¹ • y)) =
      fun y ↦ (T.pl.Om0 τ / T.pl.base.N0 ^ 2 * g.r₀) * GΨ (bτ, y) := by
    funext y
    exact timeReg_zero_base_ring_s_pot_3_aux_Ψ_ident T b τ y
  have hGs : ContDiff ℝ ∞ (fun y ↦ GΨ (bτ, y)) := by
    have h := (timeReg_zero_base_ring_s_pot_3_aux_pieces Pr T.pl.base.N0 b.ell0)
    exact ((h.1.cos.mul h.2).comp (contDiff_const.prodMk contDiff_id))
  obtain ⟨hpg, hL⟩ := timeReg_zero_base_ring_s_pot_3_aux_ops_const_mul g.r₀
      (T.pl.Om0 τ / T.pl.base.N0 ^ 2 * g.r₀)
    (fun y ↦ GΨ (bτ, y)) hGs (x + T.xc τ)
  constructor
  · rw [hu']
    change -((Ring3D.rr g.r₀ (x + T.xc τ))⁻¹) • perpGrad _ (x + T.xc τ) = _
    rw [hΨ, hpg, smul_smul, smul_smul, smul_smul]
    ring_nf
  · rw [hω']
    change -(Ring3D.rr g.r₀ (x + T.xc τ))⁻¹ * Ring3D.Lop g.r₀ _ (x + T.xc τ) = _
    rw [hΨ, hL]
    ring

/-- The base velocity and vorticity profiles satisfy `ShapeHyp`. -/
private theorem timeReg_zero_base_ring_s_pot_3_aux_GUω (g : RingGeom) (Pr : Profiles)
    (b : RingBaseParams g)
    (N₀ : ℝ) (hN : N₀ ≠ 0) :
    let GΨ : R2 × R2 → ℝ := fun q ↦
      Real.cos (N₀ * (inner ℝ (frameE2 (q.1 0)) q.2 + q.1 1)) * Pr.f (b.ell0⁻¹ • q.2)
    let GU : R2 × R2 → R2 := fun q ↦
      g.r₀ • (-((Ring3D.rr g.r₀ q.2)⁻¹) • perpGrad (fun y ↦ GΨ (q.1, y)) q.2)
    let Gω : R2 × R2 → ℝ := fun q ↦
      g.r₀ * (-((Ring3D.rr g.r₀ q.2)⁻¹) * Ring3D.Lop g.r₀ (fun y ↦ GΨ (q.1, y)) q.2)
    (∀ i : Fin 2, ContDiff ℝ ∞ (fun q ↦ GU q i)) ∧ ContDiff ℝ ∞ Gω ∧
    (∀ i : Fin 2, ∀ (n : ℤ) (b' x : R2), GU (b' + ((n : ℝ) * (2 * π)) • e 0, x) i = GU (b', x) i) ∧
    (∀ i : Fin 2, ∀ (n : ℤ) (b' x : R2),
      GU (b' + ((n : ℝ) * (2 * π / N₀)) • e 1, x) i = GU (b', x) i) ∧
    (∀ (n : ℤ) (b' x : R2), Gω (b' + ((n : ℝ) * (2 * π)) • e 0, x) = Gω (b', x)) ∧
    (∀ (n : ℤ) (b' x : R2), Gω (b' + ((n : ℝ) * (2 * π / N₀)) • e 1, x) = Gω (b', x)) ∧
    (∀ i : Fin 2, ∀ (b' x : R2), b.ell0 < ‖x‖ → GU (b', x) i = 0) ∧
    (∀ (b' x : R2), b.ell0 < ‖x‖ → Gω (b', x) = 0) := by
  intro GΨ GU Gω
  have hℓ := b.ell0_pos
  have hℓr : b.ell0 < g.r₀ := by have := b.ell0_le; have := g.R₀_le; have := g.R₀_pos; linarith
  obtain ⟨hGΨ, hper0, hper1, hzero⟩ := timeReg_zero_base_ring_s_pot_3_aux_profile Pr N₀ b.ell0 hN
    hℓ Real.contDiff_cos Real.cos_add_int_mul_two_pi
  have hP := fun j ↦ timeReg_zero_base_ring_s_pot_3_aux_pdShape GΨ hGΨ b.ell0 hzero j
  have hPP := fun j k ↦ timeReg_zero_base_ring_s_pot_3_aux_pdShape (fun q ↦
      pd j (fun y ↦ GΨ (q.1, y)) q.2) (hP j).1 b.ell0 (hP j).2.1 k
  have hsl0 : ∀ (n : ℤ) (b' : R2), (fun y ↦ GΨ (b' + ((n : ℝ) * (2 * π)) • e 0, y)) =
      fun y ↦ GΨ (b', y) :=
    fun n b' ↦ funext fun y ↦ hper0 n b' y
  have hsl1 : ∀ (n : ℤ) (b' : R2), (fun y ↦ GΨ (b' + ((n : ℝ) * (2 * π / N₀)) • e 1, y)) =
      fun y ↦ GΨ (b', y) :=
    fun n b' ↦ funext fun y ↦ hper1 n b' y
  have hGU : ∀ q : R2 × R2, GU q 0 =
      g.r₀ * ((Ring3D.rr g.r₀ q.2)⁻¹ * pd 1 (fun y ↦ GΨ (q.1, y)) q.2) ∧
      GU q 1 = g.r₀ * (-((Ring3D.rr g.r₀ q.2)⁻¹ * pd 0 (fun y ↦ GΨ (q.1, y)) q.2)) := fun q ↦ by
    constructor <;> simp [GU, perpGrad, e]
  have hGω : ∀ q : R2 × R2, Gω q = g.r₀ * (-((Ring3D.rr g.r₀ q.2)⁻¹ *
      (pd 1 (fun y' ↦ pd 1 (fun y ↦ GΨ (q.1, y)) y') q.2 - (Ring3D.rr g.r₀ q.2)⁻¹ *
        pd 1 (fun y ↦ GΨ (q.1, y)) q.2 +
        pd 0 (fun y' ↦ pd 0 (fun y ↦ GΨ (q.1, y)) y') q.2))) := fun q ↦ by
    simp only [Gω, Ring3D.Lop, neg_mul]
  obtain ⟨hW1, hW1z⟩ := timeReg_zero_base_ring_s_pot_3_aux_weightShape g.r₀ b.ell0 hℓr _
      (hP 1).1 (hP 1).2.1
  obtain ⟨hW0, hW0z⟩ := timeReg_zero_base_ring_s_pot_3_aux_weightShape g.r₀ b.ell0 hℓr _
      (hP 0).1 (hP 0).2.1
  have hInner : ContDiff ℝ ∞ (fun q : R2 × R2 ↦ pd 1 (fun y' ↦ pd 1 (fun y ↦ GΨ (q.1, y)) y') q.2 -
      (Ring3D.rr g.r₀ q.2)⁻¹ * pd 1 (fun y ↦ GΨ (q.1, y)) q.2 +
        pd 0 (fun y' ↦ pd 0 (fun y ↦ GΨ (q.1, y)) y') q.2) :=
    ((hPP 1 1).1.sub hW1).add (hPP 0 0).1
  have hInnerz : ∀ (b' x : R2), b.ell0 < ‖x‖ → pd 1 (fun y' ↦ pd 1 (fun y ↦ GΨ (b', y)) y') x -
      (Ring3D.rr g.r₀ x)⁻¹ * pd 1 (fun y ↦ GΨ (b', y)) x +
        pd 0 (fun y' ↦ pd 0 (fun y ↦ GΨ (b', y)) y') x = 0 := by
    intro b' x hx
    rw [(hPP 1 1).2.1 b' x hx, (hPP 0 0).2.1 b' x hx, (hP 1).2.1 b' x hx]; ring
  obtain ⟨hWL, hWLz⟩ := timeReg_zero_base_ring_s_pot_3_aux_weightShape g.r₀ b.ell0 hℓr
    (fun q : R2 × R2 ↦ pd 1 (fun y' ↦ pd 1 (fun y ↦ GΨ (q.1, y)) y') q.2 -
      (Ring3D.rr g.r₀ q.2)⁻¹ * pd 1 (fun y ↦ GΨ (q.1, y)) q.2 +
        pd 0 (fun y' ↦ pd 0 (fun y ↦ GΨ (q.1, y)) y') q.2)
    hInner hInnerz
  refine ⟨fun i ↦ ?_, ?_, fun i n b' x ↦ ?_, fun i n b' x ↦ ?_, fun n b' x ↦ ?_, fun n b' x ↦
      ?_, fun i b' x hx ↦ ?_, fun b' x hx ↦ ?_⟩
  · fin_cases i
    · have : (fun q ↦ GU q 0) = fun q ↦
          g.r₀ * ((Ring3D.rr g.r₀ q.2)⁻¹ * pd 1 (fun y ↦ GΨ (q.1, y)) q.2) := funext fun q ↦
          (hGU q).1
      simp only [Fin.zero_eta, Fin.isValue]; rw [this]; exact contDiff_const.mul hW1
    · have : (fun q ↦ GU q 1) = fun q ↦
          g.r₀ * (-((Ring3D.rr g.r₀ q.2)⁻¹ * pd 0 (fun y ↦ GΨ (q.1, y)) q.2)) := funext fun q ↦
          (hGU q).2
      simp only [Fin.mk_one, Fin.isValue]; rw [this]; exact contDiff_const.mul hW0.neg
  · have : Gω = fun q ↦ g.r₀ *
        (-((Ring3D.rr g.r₀ q.2)⁻¹ * (pd 1 (fun y' ↦ pd 1 (fun y ↦ GΨ (q.1, y)) y') q.2 -
        (Ring3D.rr g.r₀ q.2)⁻¹ * pd 1 (fun y ↦ GΨ (q.1, y)) q.2 +
          pd 0 (fun y' ↦ pd 0 (fun y ↦ GΨ (q.1, y)) y') q.2))) := funext hGω
    rw [this]; exact contDiff_const.mul hWL.neg
  · simp only [GU]; rw [hsl0 n b']
  · simp only [GU]; rw [hsl1 n b']
  · simp only [Gω]; rw [hsl0 n b']
  · simp only [Gω]; rw [hsl1 n b']
  · fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue]; rw [(hGU (b', x)).1]; simp only;
          rw [hW1z b' x hx, mul_zero]
    · simp only [Fin.mk_one, Fin.isValue]; rw [(hGU (b', x)).2]; simp only;
          rw [hW0z b' x hx, neg_zero, mul_zero]
  · rw [hGω (b', x)]; simp only; rw [hWLz b' x hx, neg_zero, mul_zero]

/-- Bound for the `n`-th time derivative of `f(s) R(φ(s))` from bounds on `f`, the profile `R` and
the path `φ`. -/
private theorem timeReg_zero_base_ring_s_cyl_8_aux_template (R : R2 × R2 → ℝ)
    (hR : ContDiff ℝ ∞ R) (n : ℕ)
    (Cw : ℝ) (hCw0 : 0 ≤ Cw)
    (hCw : ∀ i ≤ n, ∀ z : R2 × R2, ‖iteratedFDeriv ℝ i R z‖ ≤ Cw)
    (φ : ℝ → R2 × R2) (f : ℝ → ℝ) (τ : ℝ) (hτ : 0 < τ) (hφ : ContDiffOn ℝ ∞ φ (Icc 0 τ))
    (hf : ContDiffOn ℝ ∞ f (Icc 0 τ))
    (D Fb : ℝ) (hD1 : 1 ≤ D) (hFb0 : 0 ≤ Fb) (t : ℝ) (ht : t ∈ Icc 0 τ)
    (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDerivWithin ℝ i φ (Icc 0 τ) t‖ ≤ D ^ i)
    (hFb : ∀ i ≤ n, |iteratedDerivWithin i f (Icc 0 τ) t| ≤ Fb) :
    |iteratedDerivWithin n (fun s ↦ f s * R (φ s)) (Icc 0 τ) t| ≤
        2 ^ n * Fb * ((n.factorial : ℝ) * Cw * D ^ n) := by
  have hU : UniqueDiffOn ℝ (Icc 0 τ) := uniqueDiffOn_Icc hτ
  set gφ : ℝ → ℝ := fun s ↦ R (φ s)
  have hgs : ContDiffOn ℝ ∞ gφ (Icc 0 τ) := hR.comp_contDiffOn hφ
  have hchain : ∀ m ≤ n, ‖iteratedFDerivWithin ℝ m gφ (Icc 0 τ) t‖ ≤
      (m.factorial : ℝ) * Cw * D ^ m := by
    intro m hm
    have h := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (g := R) (f := φ) (n := m) (s := Icc 0 τ)
        (t := univ) (x := t)
      (N := ((⊤ : ℕ∞) : ℕ∞ω)) hR.contDiffOn hφ (by exact_mod_cast le_top) uniqueDiffOn_univ hU
        (mapsTo_univ _ _) ht
      (C := Cw) (D := D) (fun i hi ↦ by rw [iteratedFDerivWithin_univ]; exact hCw i (hi.trans hm) _)
      (fun i hi1 hi2 ↦ hD i hi1 (hi2.trans hm))
    exact h
  have hL := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (A := ℝ) (n := n)
      (N := ((⊤ : ℕ∞) : ℕ∞ω)) hf hgs hU ht
    (by exact_mod_cast le_top)
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, Real.norm_eq_abs] at hL
  refine hL.trans ?_
  rw [mul_assoc (2 ^ n) Fb]
  apply Core.sum_choose_mul_le (b := fun j ↦ ‖iteratedFDerivWithin ℝ j gφ (Icc 0 τ) t‖)
  intro i hin
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin (f := f), Real.norm_eq_abs]
  have hchain' : ((n - i).factorial : ℝ) * Cw * D ^ (n - i) ≤
      (n.factorial : ℝ) * Cw * D ^ n := by
    have h := mul_le_mul_of_nonneg_left
      (Core.factorial_mul_pow_le (Nat.sub_le n i) hD1) hCw0
    convert h using 1 <;> ring
  exact mul_le_mul (hFb i hin) ((hchain (n - i) (Nat.sub_le n i)).trans hchain')
    (norm_nonneg _) hFb0

/-- The `i`-th derivative of `s ↦ a s • e₀ + b s • e₁` at `t` has norm at most
`|a⁽ⁱ⁾ t| + |b⁽ⁱ⁾ t|`. -/
private theorem norm_iteratedFDerivWithin_smul_e_add_smul_e_le {S : Set ℝ} {t : ℝ} {i : ℕ}
    {a b : ℝ → ℝ} (hU : UniqueDiffOn ℝ S) (ht : t ∈ S) (ha : ContDiffWithinAt ℝ i a S t)
    (hb : ContDiffWithinAt ℝ i b S t) :
    ‖iteratedFDerivWithin ℝ i (fun s ↦ a s • (e 0 : R2) + b s • (e 1 : R2)) S t‖ ≤
      |iteratedDerivWithin i a S t| + |iteratedDerivWithin i b S t| := by
  have ha' : ContDiffWithinAt ℝ i (fun s ↦ a s • (e 0 : R2)) S t := ha.smul contDiffWithinAt_const
  have hb' : ContDiffWithinAt ℝ i (fun s ↦ b s • (e 1 : R2)) S t := hb.smul contDiffWithinAt_const
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
    show (fun s ↦ a s • (e 0 : R2) + b s • (e 1 : R2)) = (fun s ↦ a s • (e 0 : R2)) +
      fun s ↦ b s • (e 1 : R2) from rfl,
    iteratedDerivWithin_add ht hU ha' hb', iteratedDerivWithin_smul_const ht hU ha,
    iteratedDerivWithin_smul_const ht hU hb]
  exact norm_smul_e_add_smul_e_le _ _

/-- The parameter path `(ψ e₀ + d e₁, x + p)` has derivatives at most `(2D)^i`. -/
private theorem timeReg_zero_base_ring_s_cyl_8_aux_path {τ₁ : ℝ} (hτ : 0 < τ₁) (ψ d : ℝ → ℝ)
    (p : ℝ → R2) (x : R2)
    (hψ : ContDiffOn ℝ ∞ ψ (Icc 0 τ₁)) (hd : ContDiffOn ℝ ∞ d (Icc 0 τ₁))
    (hp : ContDiffOn ℝ ∞ p (Icc 0 τ₁))
    (n : ℕ) (D : ℝ) (hD1 : 1 ≤ D) (t : ℝ) (ht : t ∈ Icc 0 τ₁)
    (hψr : ∀ i, 1 ≤ i → i ≤ n → |iteratedDerivWithin i ψ (Icc 0 τ₁) t| ≤ D ^ i)
    (hdr : ∀ i, 1 ≤ i → i ≤ n → |iteratedDerivWithin i d (Icc 0 τ₁) t| ≤ D ^ i)
    (hpr : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedDerivWithin i p (Icc 0 τ₁) t‖ ≤ D ^ i) :
    ContDiffOn ℝ ∞ (fun s ↦ (((ψ s) • (e 0 : R2) + (d s) • (e 1 : R2), x + p s) : R2 × R2))
      (Icc 0 τ₁) ∧
    ∀ i, 1 ≤ i → i ≤ n →
      ‖iteratedFDerivWithin ℝ i (fun s ↦
        (((ψ s) • (e 0 : R2) + (d s) • (e 1 : R2), x + p s) : R2 × R2)) (Icc 0 τ₁) t‖ ≤
        (2 * D) ^ i := by
  have hU : UniqueDiffOn ℝ (Icc 0 τ₁) := uniqueDiffOn_Icc hτ
  have hP : ContDiffOn ℝ ∞ (fun s ↦ (ψ s) • (e 0 : R2) + (d s) • (e 1 : R2)) (Icc 0 τ₁) :=
    (hψ.smul contDiffOn_const).add (hd.smul contDiffOn_const)
  have hX : ContDiffOn ℝ ∞ (fun s ↦ x + p s) (Icc 0 τ₁) := contDiffOn_const.add hp
  refine ⟨hP.prodMk hX, fun i hi1 hin ↦ ?_⟩
  rw [iteratedFDerivWithin_prodMk ((hP t ht).of_le (by exact_mod_cast le_top))
      ((hX t ht).of_le (by exact_mod_cast le_top))
    hU ht le_rfl, ContinuousMultilinearMap.opNorm_prod]
  have hψi : ContDiffWithinAt ℝ i ψ (Icc 0 τ₁) t := (hψ t ht).of_le (by exact_mod_cast le_top)
  have hdi : ContDiffWithinAt ℝ i d (Icc 0 τ₁) t := (hd t ht).of_le (by exact_mod_cast le_top)
  have h1 : ‖iteratedFDerivWithin ℝ i (fun s ↦ (ψ s) • (e 0 : R2) + (d s) • (e 1 : R2)) (Icc 0 τ₁)
      t‖ ≤ (2 * D) ^ i := by
    refine (norm_iteratedFDerivWithin_smul_e_add_smul_e_le hU ht hψi hdi).trans ?_
    have := hψr i hi1 hin; have := hdr i hi1 hin
    have hDi : 0 ≤ D ^ i := by positivity
    calc |iteratedDerivWithin i ψ (Icc 0 τ₁) t| + |iteratedDerivWithin i d (Icc 0 τ₁) t| ≤
          2 * D ^ i := by linarith
      _ ≤ 2 ^ i * D ^ i := by
          have : (2 : ℝ) ≤ 2 ^ i := by
            calc (2 : ℝ) = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ i := pow_le_pow_right₀ (by norm_num) hi1
          nlinarith
      _ = (2 * D) ^ i := by rw [mul_pow]
  have h2 : ‖iteratedFDerivWithin ℝ i (fun s ↦ x + p s) (Icc 0 τ₁) t‖ ≤ (2 * D) ^ i := by
    rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
    have heq : iteratedDerivWithin i (fun s ↦ x + p s) (Icc 0 τ₁) t =
        iteratedDerivWithin i p (Icc 0 τ₁) t := by
      rw [show (fun s ↦ x + p s) = (fun _ ↦ x) + p from rfl,
        iteratedDerivWithin_add ht hU contDiffWithinAt_const
          ((hp t ht).of_le (by exact_mod_cast le_top)),
        iteratedDerivWithin_const]
      simp [Nat.pos_iff_ne_zero.1 hi1]
    rw [heq]
    refine (hpr i hi1 hin).trans ?_
    rw [mul_pow]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  exact max_le h1 h2

/-- The shifted base phase `c₀ - ⟨e₂(ψ), x_c⟩` is smooth with an explicit derivative. -/
private theorem timeReg_zero_base_ring_s_cyl_8_aux_dphase (T : Tower.TowerData g κc Pr) {T₁ T₂ : ℝ}
    (h0 : 0 < T₁) (h12 : T₁ < T₂)
    (hψ : ContDiffOn ℝ ∞ T.pl.ψ (Icc 0 T₁)) (hxc : ContDiffOn ℝ ∞ T.xc (Icc 0 T₂)) :
    let dph : ℝ → ℝ := fun s ↦ T.basePhaseOff s - inner ℝ (frameE2 (T.pl.ψ s)) (T.xc s)
    ContDiffOn ℝ ∞ T.basePhaseOff (Icc 0 T₁) ∧ ContDiffOn ℝ ∞ dph (Icc 0 T₁) ∧
    ∀ s ∈ Icc 0 T₁, derivWithin dph (Icc 0 T₁) s =
      -(derivWithin T.pl.ψ (Icc 0 T₁) s) *
        inner ℝ ((-Real.cos (T.pl.ψ s)) • (e 0 : R2) +
          (-Real.sin (T.pl.ψ s)) • (e 1 : R2)) (T.xc s) := by
  intro dph
  have hU : UniqueDiffOn ℝ (Icc 0 T₁) := uniqueDiffOn_Icc h0
  have hU₂ : UniqueDiffOn ℝ (Icc 0 T₂) := uniqueDiffOn_Icc (h0.trans h12)
  have hdx : ContDiffOn ℝ ∞ (derivWithin T.xc (Icc 0 T₂)) (Icc 0 T₂) :=
    ((contDiffOn_infty_iff_derivWithin hU₂).1 hxc).2
  have hveq : ∀ s ∈ Icc 0 T₁, T.xcDot s = derivWithin T.xc (Icc 0 T₂) s := by
    intro s hs
    change derivWithin T.xc (Ici 0) s = _
    apply derivWithin_congr_set
    filter_upwards [Iio_mem_nhds (lt_of_le_of_lt hs.2 h12)] with u hu
    apply propext
    exact ⟨fun h ↦ ⟨h, (mem_Iio.1 hu).le⟩, fun h ↦ h.1⟩
  have hveq' : ∀ s ∈ Icc 0 T₁, derivWithin T.xc (Icc 0 T₁) s = T.xcDot s := by
    intro s hs
    rw [hveq s hs]
    exact derivWithin_subset (Icc_subset_Icc le_rfl h12.le) (hU s hs)
      ((hxc.differentiableOn (by simp)) s ⟨hs.1, hs.2.trans h12.le⟩)
  have hv : ContDiffOn ℝ ∞ T.xcDot (Icc 0 T₁) :=
    (hdx.mono (Icc_subset_Icc le_rfl h12.le)).congr hveq
  have hxc₁ : ContDiffOn ℝ ∞ T.xc (Icc 0 T₁) := hxc.mono (Icc_subset_Icc le_rfl h12.le)
  have hξeq : ∀ s, T.pl.xiN 0 s = frameE2 (T.pl.ψ s) := fun s ↦ by simp [Tower.TowerData.xiN]
  have hfr : ContDiffOn ℝ ∞ (fun s ↦ frameE2 (T.pl.ψ s)) (Icc 0 T₁) := by
    unfold frameE2
    exact ((Real.contDiff_sin.comp_contDiffOn hψ).neg.smul contDiffOn_const).add
      ((Real.contDiff_cos.comp_contDiffOn hψ).smul contDiffOn_const)
  have hg : ContDiffOn ℝ ∞ (fun u ↦ inner ℝ (T.pl.xiN 0 u) (T.xcDot u)) (Icc 0 T₁) :=
    (hfr.congr fun s _ ↦ hξeq s).inner ℝ hv
  obtain ⟨hc, hc'⟩ := timeReg_zero_base_ring_s_cyl_8_aux_primitive (fun u ↦
      inner ℝ (T.pl.xiN 0 u) (T.xcDot u)) h0 hg
  have hcdef : T.basePhaseOff = fun s ↦ ∫ u in (0 : ℝ)..s, inner ℝ (T.pl.xiN 0 u) (T.xcDot u) := rfl
  have hcC : ContDiffOn ℝ ∞ T.basePhaseOff (Icc 0 T₁) := hcdef ▸ hc
  have hinC : ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (frameE2 (T.pl.ψ s)) (T.xc s)) (Icc 0 T₁) :=
    hfr.inner ℝ hxc₁
  refine ⟨hcC, hcC.sub hinC, fun s hs ↦ ?_⟩
  have hψd : HasDerivWithinAt T.pl.ψ (derivWithin T.pl.ψ (Icc 0 T₁) s) (Icc 0 T₁) s :=
    ((hψ.differentiableOn (by simp)) s hs).hasDerivWithinAt
  set ψ' : ℝ := derivWithin T.pl.ψ (Icc 0 T₁) s
  have h1 : HasDerivWithinAt (fun s ↦ (-Real.sin (T.pl.ψ s)) • (e 0 : R2))
      ((-(Real.cos (T.pl.ψ s) * ψ')) • (e 0 : R2))
      (Icc 0 T₁) s :=
        ((Real.hasDerivAt_sin (T.pl.ψ s)).comp_hasDerivWithinAt s hψd).neg.smul_const (e 0 : R2)
  have h2 : HasDerivWithinAt (fun s ↦ (Real.cos (T.pl.ψ s)) • (e 1 : R2))
      ((-Real.sin (T.pl.ψ s) * ψ') • (e 1 : R2))
      (Icc 0 T₁) s :=
        ((Real.hasDerivAt_cos (T.pl.ψ s)).comp_hasDerivWithinAt s hψd).smul_const (e 1 : R2)
  have hfrd : HasDerivWithinAt (fun s ↦ frameE2 (T.pl.ψ s))
      ((-(Real.cos (T.pl.ψ s) * ψ')) • (e 0 : R2) + (-Real.sin (T.pl.ψ s) * ψ') • (e 1 : R2))
        (Icc 0 T₁) s := by
    have h := h1.add h2
    exact h
  have hxd : HasDerivWithinAt T.xc (T.xcDot s) (Icc 0 T₁) s := by
    have := ((hxc₁.differentiableOn (by simp)) s hs).hasDerivWithinAt
    rwa [hveq' s hs] at this
  have hind := hfrd.inner ℝ hxd
  have hcd : HasDerivWithinAt T.basePhaseOff (inner ℝ (frameE2 (T.pl.ψ s)) (T.xcDot s))
      (Icc 0 T₁) s := by
    grind
  have hdd := hcd.sub hind
  change derivWithin (T.basePhaseOff - fun t ↦ inner ℝ (frameE2 (T.pl.ψ t)) (T.xc t))
      (Icc 0 T₁) s = _
  rw [hdd.derivWithin (hU s hs)]
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
  ring

/-- Rows of the frame vector `(-cos ψ, -sin ψ)` along ψ. -/
private theorem timeReg_zero_base_ring_s_cyl_8_aux_Frows {τ₁ : ℝ} (hτ : 0 < τ₁) (ψ : ℝ → ℝ)
    (hψ : ContDiffOn ℝ ∞ ψ (Icc 0 τ₁))
    (D : ℝ) (t : ℝ) (ht : t ∈ Icc 0 τ₁) (n : ℕ)
    (hψr : ∀ l, 1 ≤ l → l ≤ n → |iteratedDerivWithin l ψ (Icc 0 τ₁) t| ≤ D ^ l) :
    ∀ q ≤ n, ‖iteratedFDerivWithin ℝ q (fun s ↦
      (-Real.cos (ψ s)) • (e 0 : R2) + (-Real.sin (ψ s)) • (e 1 : R2)) (Icc 0 τ₁) t‖ ≤
      2 * ((q.factorial : ℝ) * 1 * D ^ q) := by
  intro q hq
  have hU : UniqueDiffOn ℝ (Icc 0 τ₁) := uniqueDiffOn_Icc hτ
  have hng : ContDiff ℝ ∞ (fun b : ℝ ↦ -Real.cos b) := Real.contDiff_cos.neg
  have hns : ContDiff ℝ ∞ (fun b : ℝ ↦ -Real.sin b) := Real.contDiff_sin.neg
  have hcb : ∀ i ≤ q, ∀ b : ℝ, |iteratedDeriv i (fun b : ℝ ↦ -Real.cos b) b| ≤ 1 := fun i _ b ↦ by
    rw [show (fun b : ℝ ↦ -Real.cos b) = -Real.cos from rfl, iteratedDeriv_neg, abs_neg]
    exact (base_time_rows_aux_trig_bdd i b).2
  have hsb : ∀ i ≤ q, ∀ b : ℝ, |iteratedDeriv i (fun b : ℝ ↦ -Real.sin b) b| ≤ 1 := fun i _ b ↦ by
    rw [show (fun b : ℝ ↦ -Real.sin b) = -Real.sin from rfl, iteratedDeriv_neg, abs_neg]
    exact (base_time_rows_aux_trig_bdd i b).1
  have hψq : ∀ i, 1 ≤ i → i ≤ q → |iteratedDerivWithin i ψ (Icc 0 τ₁) t| ≤ D ^ i :=
    fun i hi1 hiq ↦ hψr i hi1 (hiq.trans hq)
  have h1 := base_time_rows_aux_chain _ hng q 1 hcb ψ τ₁ hτ hψ D t ht hψq
  have h2 := base_time_rows_aux_chain _ hns q 1 hsb ψ τ₁ hτ hψ D t ht hψq
  have hc1 : ContDiffWithinAt ℝ q (fun s ↦ -Real.cos (ψ s)) (Icc 0 τ₁) t :=
    ((hng.comp_contDiffOn hψ) t ht).of_le (by exact_mod_cast le_top)
  have hc2 : ContDiffWithinAt ℝ q (fun s ↦ -Real.sin (ψ s)) (Icc 0 τ₁) t :=
    ((hns.comp_contDiffOn hψ) t ht).of_le (by exact_mod_cast le_top)
  refine (norm_iteratedFDerivWithin_smul_e_add_smul_e_le hU ht hc1 hc2).trans ?_
  linarith

/-- Rows of the shifted base phase. -/
private theorem timeReg_zero_base_ring_s_cyl_8_aux_drows {τ₁ : ℝ} (hτ : 0 < τ₁)
    (ψ dph : ℝ → ℝ) (xc : ℝ → R2)
    (hψ : ContDiffOn ℝ ∞ ψ (Icc 0 τ₁)) (hxc : ContDiffOn ℝ ∞ xc (Icc 0 τ₁))
    (n : ℕ) (D X : ℝ) (hD1 : 1 ≤ D) (hX0 : 0 ≤ X) (t : ℝ) (ht : t ∈ Icc 0 τ₁)
    (hψr : ∀ l, 1 ≤ l → l ≤ n + 1 → |iteratedDerivWithin l ψ (Icc 0 τ₁) t| ≤ D ^ l)
    (hxr : ∀ l ≤ n, ‖iteratedFDerivWithin ℝ l xc (Icc 0 τ₁) t‖ ≤ X)
    (hd' : ∀ s ∈ Icc 0 τ₁, derivWithin dph (Icc 0 τ₁) s =
      -(derivWithin ψ (Icc 0 τ₁) s) * inner ℝ ((-Real.cos (ψ s)) • (e 0 : R2) +
        (-Real.sin (ψ s)) • (e 1 : R2)) (xc s)) :
    ∀ i, 1 ≤ i → i ≤ n + 1 → |iteratedDerivWithin i dph (Icc 0 τ₁) t| ≤
      4 ^ i * (i.factorial : ℝ) * D ^ (2 * i) * X := by
  intro i hi1 hin
  have hU : UniqueDiffOn ℝ (Icc 0 τ₁) := uniqueDiffOn_Icc hτ
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  set F : ℝ → R2 := fun s ↦ (-Real.cos (ψ s)) • (e 0 : R2) + (-Real.sin (ψ s)) • (e 1 : R2) with hF
  set σ : ℝ → ℝ := fun s ↦ inner ℝ (F s) (xc s) with hσ
  set ψ' : ℝ → ℝ := derivWithin ψ (Icc 0 τ₁) with hψ'
  have hψ'C : ContDiffOn ℝ ∞ ψ' (Icc 0 τ₁) := ((contDiffOn_infty_iff_derivWithin hU).1 hψ).2
  have hFC : ContDiffOn ℝ ∞ F (Icc 0 τ₁) :=
    ((Real.contDiff_cos.neg.comp_contDiffOn hψ).smul contDiffOn_const).add
      ((Real.contDiff_sin.neg.comp_contDiffOn hψ).smul contDiffOn_const)
  have hσC : ContDiffOn ℝ ∞ σ (Icc 0 τ₁) := hFC.inner ℝ hxc
  have hstep : iteratedDerivWithin (m + 1) dph (Icc 0 τ₁) t =
      -iteratedDerivWithin m (fun s ↦ ψ' s * σ s) (Icc 0 τ₁) t := by
    rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr (f := derivWithin dph (Icc 0 τ₁))
      (g := fun s ↦ -(ψ' s * σ s)) (fun s hs ↦ by rw [hd' s hs]; simp [hψ', hσ, hF]) ht,
      iteratedDerivWithin_fun_neg]
  rw [hstep, abs_neg]
  have hL := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (A := ℝ) (n := m)
      (N := ((⊤ : ℕ∞) : ℕ∞ω)) hψ'C hσC hU ht
    (by exact_mod_cast le_top)
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, Real.norm_eq_abs] at hL
  refine hL.trans ?_
  have hB : ‖(innerSL ℝ : R2 →L[ℝ] R2 →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by rw [innerSL_apply_norm, one_mul]
  have hσr : ∀ r ≤ m, ‖iteratedFDerivWithin ℝ r σ (Icc 0 τ₁) t‖ ≤
      2 ^ r * (2 * ((r.factorial : ℝ) * D ^ r)) * X := by
    intro r hr
    have h := ContinuousLinearMap.norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
        (innerSL ℝ : R2 →L[ℝ] R2 →L[ℝ] ℝ)
      (f := F) (g := xc) (N := ((⊤ : ℕ∞) : ℕ∞ω))
        (n := r) hFC hxc hU ht (by exact_mod_cast le_top) hB
    refine h.trans ?_
    rw [mul_assoc (2 ^ r) (2 * ((r.factorial : ℝ) * D ^ r))]
    apply Core.sum_choose_mul_le (b := fun j ↦ ‖iteratedFDerivWithin ℝ j xc (Icc 0 τ₁) t‖)
    intro q hqr
    have hF1 := timeReg_zero_base_ring_s_cyl_8_aux_Frows hτ ψ hψ D t ht (n + 1) hψr q (by omega)
    have hF2 : 2 * ((q.factorial : ℝ) * 1 * D ^ q) ≤ 2 * ((r.factorial : ℝ) * D ^ r) := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (Core.factorial_mul_pow_le hqr hD1) (by norm_num : (0 : ℝ) ≤ 2)
    exact mul_le_mul (hF1.trans hF2) (hxr (r - q) (by omega)) (norm_nonneg _) (by positivity)
  have hS : ∑ l ∈ Finset.range (m + 1), (m.choose l : ℝ) *
      ‖iteratedFDerivWithin ℝ l ψ' (Icc 0 τ₁) t‖ *
      ‖iteratedFDerivWithin ℝ (m - l) σ (Icc 0 τ₁) t‖ ≤
      2 ^ m * (D ^ (m + 1) * (2 ^ m * (2 * ((m.factorial : ℝ) * D ^ m)) * X)) := by
    apply Core.sum_choose_mul_le (b := fun j ↦ ‖iteratedFDerivWithin ℝ j σ (Icc 0 τ₁) t‖)
    intro l hlm
    have h1 : ‖iteratedFDerivWithin ℝ l ψ' (Icc 0 τ₁) t‖ ≤ D ^ (m + 1) := by
      rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, Real.norm_eq_abs, hψ',
        ← iteratedDerivWithin_succ']
      exact (hψr (l + 1) (by omega) (by omega)).trans (pow_le_pow_right₀ hD1 (by omega))
    have h3 : 2 ^ (m - l) * (2 * (((m - l).factorial : ℝ) * D ^ (m - l))) * X ≤
        2 ^ m * (2 * ((m.factorial : ℝ) * D ^ m)) * X := by
      have hfacpow := Core.factorial_mul_pow_le (Nat.sub_le m l) hD1
      have h2p : (2 : ℝ) ^ (m - l) ≤ 2 ^ m :=
        pow_le_pow_right₀ (by norm_num) (Nat.sub_le m l)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul h2p (mul_le_mul_of_nonneg_left hfacpow (by norm_num))
          (by positivity) (by positivity)) hX0
    exact mul_le_mul h1 ((hσr (m - l) (by omega)).trans h3) (norm_nonneg _) (by positivity)
  refine hS.trans ?_
  have hfac : (m.factorial : ℝ) ≤ ((m + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ m)
  have hlhs : 2 ^ m * (D ^ (m + 1) * (2 ^ m * (2 * ((m.factorial : ℝ) * D ^ m)) * X)) =
      (2 * 4 ^ m) * (m.factorial : ℝ) * D ^ (2 * m + 1) * X := by
    have : (4 : ℝ) ^ m = 2 ^ m * 2 ^ m := by rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
    rw [this]; ring
  have hrhs : (4 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ) * D ^ (2 * (m + 1)) * X =
      (4 * 4 ^ m) * ((m + 1).factorial : ℝ) * D ^ (2 * m + 2) * X := by ring
  rw [hlhs, hrhs]
  have hD' : D ^ (2 * m + 1) ≤ D ^ (2 * m + 2) := pow_le_pow_right₀ hD1 (by omega)
  have h24 : (2 : ℝ) * 4 ^ m ≤ 4 * 4 ^ m := by nlinarith [pow_pos (show (0 : ℝ) < 4 by norm_num) m]
  have : 0 ≤ D ^ (2 * m + 1) := by positivity
  have : (0 : ℝ) ≤ m.factorial := by positivity
  have : (0 : ℝ) ≤ 2 * 4 ^ m := by positivity
  gcongr

/-- Mixed rows of a field `f(s) Q(params(s), y + p(s))`. -/
private theorem timeReg_zero_base_ring_s_cyl_8_aux_field (Q : R2 × R2 → ℝ)
    (hQ : ContDiff ℝ ∞ Q) (k n : ℕ)
    (Cw : ℝ) (hCw0 : 0 ≤ Cw)
    (hshape : ∀ w : List (Fin 2), w.length ≤ k →
      ∃ R : R2 × R2 → ℝ, ContDiff ℝ ∞ R ∧
      (∀ (b' x : R2), iteratedPartialDeriv w (fun y ↦ Q (b', y)) x = R (b', x)) ∧
        ∀ i ≤ n, ∀ z : R2 × R2, ‖iteratedFDeriv ℝ i R z‖ ≤ Cw)
    {τ₁ : ℝ} (hτ : 0 < τ₁) (ψ d f : ℝ → ℝ) (p : ℝ → R2)
    (hψ : ContDiffOn ℝ ∞ ψ (Icc 0 τ₁)) (hd : ContDiffOn ℝ ∞ d (Icc 0 τ₁))
    (hf : ContDiffOn ℝ ∞ f (Icc 0 τ₁))
    (hp : ContDiffOn ℝ ∞ p (Icc 0 τ₁))
    (D Fb : ℝ) (hD1 : 1 ≤ D) (hFb0 : 0 ≤ Fb) (t : ℝ) (ht : t ∈ Icc 0 τ₁)
    (hψr : ∀ i, 1 ≤ i → i ≤ n → |iteratedDerivWithin i ψ (Icc 0 τ₁) t| ≤ D ^ i)
    (hdr : ∀ i, 1 ≤ i → i ≤ n → |iteratedDerivWithin i d (Icc 0 τ₁) t| ≤ D ^ i)
    (hpr : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedDerivWithin i p (Icc 0 τ₁) t‖ ≤ D ^ i)
    (hFb : ∀ i ≤ n, |iteratedDerivWithin i f (Icc 0 τ₁) t| ≤ Fb)
    (F : ℝ → R2 → ℝ) (hid : ∀ s ∈ Icc 0 τ₁, ∀ y : R2, F s y =
      f s * Q ((ψ s) • (e 0 : R2) + (d s) • (e 1 : R2), y + p s)) :
    ∀ w : List (Fin 2), w.length ≤ k → ∀ x : R2,
      |iteratedPartialDeriv w (fun y ↦ iteratedDerivWithin n (fun s ↦ F s y) (Icc 0 τ₁) t) x| ≤
        2 ^ n * Fb * ((n.factorial : ℝ) * Cw * (2 * D) ^ n) := by
  intro w hw x
  obtain ⟨R, hR, hidR, hbR⟩ := hshape w hw
  set P : ℝ → R2 := fun s ↦ (ψ s) • (e 0 : R2) + (d s) • (e 1 : R2)
  set H : ℝ × R2 → ℝ := fun z ↦ f z.1 * Q (P z.1, z.2 + p z.1)
  have hPC : ContDiffOn ℝ ∞ P (Icc 0 τ₁) :=
    (hψ.smul contDiffOn_const).add (hd.smul contDiffOn_const)
  have hHs : ContDiffOn ℝ ∞ H (Icc 0 τ₁ ×ˢ univ) := by
    have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1) (Icc 0 τ₁ ×ˢ univ) :=
      hf.comp contDiffOn_fst (fun z hz ↦ hz.1)
    have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ((P z.1, z.2 + p z.1) : R2 × R2))
        (Icc 0 τ₁ ×ˢ univ) :=
      (hPC.comp contDiffOn_fst (fun z hz ↦ hz.1)).prodMk
        (contDiffOn_snd.add (hp.comp contDiffOn_fst (fun z hz ↦ hz.1)))
    exact h1.mul (hQ.comp_contDiffOn h2)
  have hFH : (fun y ↦ iteratedDerivWithin n (fun s ↦ F s y) (Icc 0 τ₁) t) =
      fun y ↦ iteratedDerivWithin n (fun s ↦ H (s, y)) (Icc 0 τ₁) t := by
    funext y
    exact iteratedDerivWithin_congr (fun s hs ↦ by rw [hid s hs y]) ht
  rw [hFH, base_time_rows_aux_comm 0 τ₁ hτ H hHs w n t ht x]
  have hinner : (fun s ↦ iteratedPartialDeriv w (fun y ↦ H (s, y)) x) = fun s ↦
      f s * R ((P s, x + p s) : R2 × R2) := by
    funext s
    change iteratedPartialDeriv w (fun y ↦ f s * Q (P s, y + p s)) x = _
    rw [Analysis.iterPartial_const_mul]
    change f s * iteratedPartialDeriv w (fun y ↦ Q (P s, y + p s)) x = _
    rw [SobolevSpace.Approximation.UpToBoundary.iteratedPartialDeriv_comp_add w
        (fun y ↦ Q (P s, y)) (p s) x, hidR]
  rw [hinner]
  obtain ⟨hφC, hφr⟩ := timeReg_zero_base_ring_s_cyl_8_aux_path hτ ψ d p x hψ hd hp n D hD1
      t ht hψr hdr hpr
  have h2D : 1 ≤ 2 * D := by linarith
  exact timeReg_zero_base_ring_s_cyl_8_aux_template R hR n Cw hCw0 hbR (fun s ↦
      ((P s, x + p s) : R2 × R2)) f τ₁ hτ hφC hf
    (2 * D) Fb h2D hFb0 t ht hφr hFb

/-- The base vorticity amplitude is smooth with rows `B + κc A₀ n! D^n`. -/
private theorem timeReg_zero_base_ring_s_cyl_8_aux_Om0rows (T : Tower.TowerData g κc Pr)
    {τ₁ : ℝ} (hτ : 0 < τ₁)
    (hψ : ContDiffOn ℝ ∞ T.pl.ψ (Icc 0 τ₁)) (n : ℕ) (D B : ℝ) (hD1 : 1 ≤ D)
    (hκA : 0 ≤ κc * T.pl.base.A0)
    (t : ℝ) (ht : t ∈ Icc 0 τ₁) (hBt : |T.pl.Om0 t| ≤ B)
    (hDt : ∀ i, 1 ≤ i → i ≤ n → |iteratedDerivWithin i T.pl.ψ (Icc 0 τ₁) t| ≤ D ^ i) :
    ContDiffOn ℝ ∞ T.pl.Om0 (Icc 0 τ₁) ∧
    ∀ i ≤ n, |iteratedDerivWithin i T.pl.Om0 (Icc 0 τ₁) t| ≤
      B + κc * T.pl.base.A0 * ((n.factorial : ℝ) * 1 * D ^ n) := by
  have hsin : ContDiffOn ℝ ∞ (fun s ↦ Real.sin (T.pl.ψ s)) (Icc 0 τ₁) :=
    Real.contDiff_sin.comp_contDiffOn hψ
  obtain ⟨hprim, -⟩ := timeReg_zero_base_ring_s_cyl_8_aux_primitive
      (fun s ↦ Real.sin (T.pl.ψ s)) hτ hsin
  have hOmC : ContDiffOn ℝ ∞ T.pl.Om0 (Icc 0 τ₁) := by
    have : T.pl.Om0 = fun t' ↦ κc * T.pl.base.A0 * ∫ τ in (0 : ℝ)..t', Real.sin (T.pl.ψ τ) := rfl
    rw [this]; exact contDiffOn_const.mul hprim
  refine ⟨hOmC, fun i hi ↦ ?_⟩
  have hpos : 0 ≤ κc * T.pl.base.A0 * ((n.factorial : ℝ) * 1 * D ^ n) := by positivity
  rcases i with _ | i
  · rw [iteratedDerivWithin_zero]; linarith
  · rw [base_time_rows_aux_Om0 T.pl τ₁ hτ hψ i t ht, abs_mul, abs_of_nonneg hκA]
    have hch := base_time_rows_aux_chain Real.sin Real.contDiff_sin i 1
      (fun l _ b' ↦ (base_time_rows_aux_trig_bdd l b').1) T.pl.ψ τ₁ hτ hψ D t ht
        (fun l hl hli ↦ hDt l hl (by omega))
    have hfac : ((i).factorial : ℝ) ≤ (n.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have hpow : D ^ i ≤ D ^ n := pow_le_pow_right₀ hD1 (by omega)
    have hDi : 0 ≤ D ^ i := by positivity
    have hmono : (i.factorial : ℝ) * 1 * D ^ i ≤ (n.factorial : ℝ) * 1 * D ^ n :=
      calc (i.factorial : ℝ) * 1 * D ^ i ≤
            (n.factorial : ℝ) * 1 * D ^ i := mul_le_mul_of_nonneg_right (by linarith) hDi
        _ ≤ (n.factorial : ℝ) * 1 * D ^ n := mul_le_mul_of_nonneg_left hpow (by positivity)
    have hB0 : 0 ≤ B := (abs_nonneg _).trans hBt
    nlinarith [mul_le_mul_of_nonneg_left (hch.trans hmono) hκA]

/-- Core of `timeReg_succ_base_ring`: the cut-off base swirl, vorticity and velocity have time rows
`CbaseRT` in `C^k`. -/
private theorem timeReg_zero_base_ring_s_cyl_8_aux_core (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (n k : ℕ) (Ψ X : ℕ → ℝ)
    (hctrl : ∀ j' ≤ n, ∀ t ∈ Ico 0 T.pl.Tstar, |iteratedDerivWithin j' T.pl.ψ (Ici 0) t| ≤ Ψ j')
    (hxc : ∀ k, ContDiffOn ℝ ∞ T.xc (Icc 0 (T.pl.t (k + 1))))
    (hxcRows : ∀ j' ≤ n, ∀ t ∈ Ico 0 T.pl.Tstar, ‖iteratedDerivWithin j' T.xc (Ici 0) t‖ ≤ X j') :
    ∀ t ∈ Ico 0 T.pl.Tstar,
      Analysis.cnorm k (SolutionConstruction.Designed.dtj n (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.θL 0 τ y else 0) t) ≤
        ENNReal.ofReal (CbaseRT Pr g b κc T Ψ X n k) ∧
      Analysis.cnorm k (SolutionConstruction.Designed.dtj n (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.omL 0 τ y else 0) t) ≤
        ENNReal.ofReal (CbaseRT Pr g b κc T Ψ X n k) ∧
      ∀ i : Fin 2, Analysis.cnormOn (Layer.halfPlaneN g (T.xc t) ∩
        Ring3D.halfPlane (3 * g.r₀ / 4)) k
        (SolutionConstruction.Designed.dtj n (fun τ y ↦
          if T.pl.tIn 0 ≤ τ then T.pl.uL 0 τ y i else 0) t) ≤
          ENNReal.ofReal (CbaseRT Pr g b κc T Ψ X n k) := by
  have hB := hT.base
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  obtain ⟨hbdd, htlt, -⟩ := Tstar_finite NStar Cr Cg T hT
  have ht0 : T.pl.t 0 = 0 := hSF.t_zero
  have hN0 : 0 < T.pl.base.N0 := by
    have h1 := hB.N0_ge; rw [hB.normalisation] at h1
    have : (0 : ℝ) < Real.sqrt 1e5 := Real.sqrt_pos.2 (by norm_num)
    linarith
  have hκA : 0 ≤ κc * T.pl.base.A0 := by rw [hB.normalisation]; norm_num
  have hℓ := b.ell0_pos
  have hΨ : ∀ l ≤ n, ∀ t ∈ Ico 0 T.pl.Tstar, |iteratedDerivWithin l T.pl.ψ (Ici 0) t| ≤
      supUpTo Ψ n 1 :=
    fun l hl t ht ↦ (hctrl l (by omega) t ht).trans (apply_le_supUpTo Ψ n 1 l hl)
  have hX : ∀ l ≤ n, ∀ t ∈ Ico 0 T.pl.Tstar, ‖iteratedDerivWithin l T.xc (Ici 0) t‖ ≤
      supUpTo X n 0 :=
    fun l hl t ht ↦ (hxcRows l (by omega) t ht).trans (apply_le_supUpTo X n 0 l hl)
  have hX0 : 0 ≤ supUpTo X n 0 := le_supUpTo _ _ _
  set Xb : ℝ := supUpTo X n 0
  set D : ℝ := supUpTo Ψ n 1
  have hD1 : 1 ≤ D := le_supUpTo _ _ _
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  set Dall : ℝ := 4 * D ^ 2 * ((n).factorial : ℝ) * (Xb + 1) with hDall
  have hfac1 : (1 : ℝ) ≤ ((n).factorial : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
  have hDall1 : 1 ≤ Dall := by
    have : (1 : ℝ) ≤ D ^ 2 := one_le_pow₀ hD1
    have : (1 : ℝ) ≤ Xb + 1 := by linarith
    calc (1 : ℝ) = 1 * 1 * 1 * 1 := by ring
      _ ≤ 4 * D ^ 2 * ((n).factorial : ℝ) * (Xb + 1) := by gcongr; linarith
  have hDDall : D ≤ Dall := by
    have hD2 : D ≤ D ^ 2 := by nlinarith
    calc D ≤ D ^ 2 := hD2
      _ = 1 * D ^ 2 * 1 * 1 := by ring
      _ ≤ 4 * D ^ 2 * ((n).factorial : ℝ) * (Xb + 1) := by gcongr <;> linarith
  have hXDall : Xb ≤ Dall := by
    have : (1 : ℝ) ≤ 4 * D ^ 2 * ((n).factorial : ℝ) := by nlinarith
    nlinarith
  set B : ℝ := κc * T.pl.base.A0 * T.pl.Tstar with hBdef
  have hTpos : 0 < T.pl.Tstar := by have := htlt 0; rwa [ht0] at this
  have hOmB : ∀ t ∈ Ico 0 T.pl.Tstar, |T.pl.Om0 t| ≤ B := by
    intro t ht
    change |κc * T.pl.base.A0 * ∫ τ in (0 : ℝ)..t, Real.sin (T.pl.ψ τ)| ≤ B
    rw [abs_mul, abs_of_nonneg hκA]
    apply mul_le_mul_of_nonneg_left _ hκA
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := 1)
        (f := fun τ ↦ Real.sin (T.pl.ψ τ))
      (fun x _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
    rw [Real.norm_eq_abs] at h
    refine h.trans ?_
    rw [sub_zero, abs_of_nonneg ht.1, one_mul]; exact ht.2.le
  set Gθ : R2 × R2 → ℝ := fun q ↦
      Real.sin (T.pl.base.N0 * (inner ℝ (frameE2 (q.1 0)) q.2 + q.1 1)) * Pr.f (b.ell0⁻¹ • q.2)
  set GΨ : R2 × R2 → ℝ := fun q ↦
      Real.cos (T.pl.base.N0 * (inner ℝ (frameE2 (q.1 0)) q.2 + q.1 1)) * Pr.f (b.ell0⁻¹ • q.2)
  set GU : R2 × R2 → R2 := fun q ↦
      g.r₀ • (-((Ring3D.rr g.r₀ q.2)⁻¹) • perpGrad (fun y ↦ GΨ (q.1, y)) q.2)
  set Gω : R2 × R2 → ℝ := fun q ↦
      g.r₀ * (-((Ring3D.rr g.r₀ q.2)⁻¹) * Ring3D.Lop g.r₀ (fun y ↦ GΨ (q.1, y)) q.2)
  have hp2 : (0 : ℝ) < 2 * π := by positivity
  have hp2N : (0 : ℝ) < 2 * π / T.pl.base.N0 := div_pos hp2 hN0
  obtain ⟨hGθs, hGθ0, hGθ1, hGθv⟩ :=
    timeReg_zero_base_ring_s_pot_3_aux_profile Pr T.pl.base.N0 b.ell0 hN0.ne' hℓ Real.contDiff_sin
      Real.sin_add_int_mul_two_pi
  obtain ⟨hGUs, hGωs, hGU0, hGU1, hGω0, hGω1, hGUv, hGωv⟩ :=
    timeReg_zero_base_ring_s_pot_3_aux_GUω g Pr b T.pl.base.N0 hN0.ne'
  have hShθ : ShapeHyp Gθ b.ell0 (2 * π) (2 * π / T.pl.base.N0) :=
    ⟨hGθs, hp2, hp2N, hGθ0, hGθ1, hGθv⟩
  have hShω : ShapeHyp Gω b.ell0 (2 * π) (2 * π / T.pl.base.N0) :=
    ⟨hGωs, hp2, hp2N, hGω0, hGω1, hGωv⟩
  have hShu : ∀ i : Fin 2, ShapeHyp (fun q ↦ GU q i) b.ell0 (2 * π) (2 * π / T.pl.base.N0) :=
    fun i ↦ ⟨hGUs i, hp2, hp2N, hGU0 i, hGU1 i, hGUv i⟩
  set Cθ : ℝ := CshapeBase Gθ b.ell0 (2 * π) (2 * π / T.pl.base.N0) k n
  set Cω : ℝ := CshapeBase Gω b.ell0 (2 * π) (2 * π / T.pl.base.N0) k n
  set Cu0 : ℝ := CshapeBase (fun q ↦ GU q 0) b.ell0 (2 * π) (2 * π / T.pl.base.N0) k n
  set Cu1 : ℝ := CshapeBase (fun q ↦ GU q 1) b.ell0 (2 * π) (2 * π / T.pl.base.N0) k n
  have hCθ0 : 0 ≤ Cθ := CshapeBase_nonneg _ _ _ _ _ _
  have hCω0 : 0 ≤ Cω := CshapeBase_nonneg _ _ _ _ _ _
  have hCu00 : 0 ≤ Cu0 := CshapeBase_nonneg _ _ _ _ _ _
  have hCu10 : 0 ≤ Cu1 := CshapeBase_nonneg _ _ _ _ _ _
  have hCθ := CshapeBase_spec Gθ b.ell0 (2 * π) (2 * π / T.pl.base.N0) hShθ k n
  have hCω := CshapeBase_spec Gω b.ell0 (2 * π) (2 * π / T.pl.base.N0) hShω k n
  have hCu0 := CshapeBase_spec (fun q ↦ GU q 0) b.ell0 (2 * π) (2 * π / T.pl.base.N0) (hShu 0) k n
  have hCu1 := CshapeBase_spec (fun q ↦ GU q 1) b.ell0 (2 * π) (2 * π / T.pl.base.N0) (hShu 1) k n
  set Fbθ : ℝ := |T.pl.base.Theta0| with hFbθ
  set FbΩ : ℝ := (B + κc * T.pl.base.A0 * ((n.factorial : ℝ) * 1 * D ^ n)) /
      T.pl.base.N0 ^ 2 with hFbΩ
  have hFbΩ0 : 0 ≤ FbΩ := by positivity
  set Cst : ℝ := 2 ^ n * ((n.factorial : ℝ) * (2 * Dall) ^ n) with hCst
  have hCst0 : 0 ≤ Cst := by positivity
  have hCeq : Cst * (Fbθ * Cθ + FbΩ * Cω + FbΩ * Cu0 + FbΩ * Cu1) ≤
      CbaseRT Pr g b κc T Ψ X n k := by
    apply le_of_eq
    have e1 : Cθ = CshapeBase (baseGθ Pr T.pl.base.N0 b.ell0) b.ell0 (2 * π)
        (2 * π / T.pl.base.N0) k n := rfl
    have e2 : Cω = CshapeBase (baseGω g Pr T.pl.base.N0 b.ell0) b.ell0 (2 * π)
        (2 * π / T.pl.base.N0) k n := rfl
    have e3 : Cu0 = CshapeBase (fun q ↦ baseGU g Pr T.pl.base.N0 b.ell0 q 0) b.ell0 (2 * π)
        (2 * π / T.pl.base.N0) k n := rfl
    have e4 : Cu1 = CshapeBase (fun q ↦ baseGU g Pr T.pl.base.N0 b.ell0 q 1) b.ell0 (2 * π)
        (2 * π / T.pl.base.N0) k n := rfl
    have hab1 : |κc * T.pl.base.A0| = κc * T.pl.base.A0 := abs_of_nonneg hκA
    have hab2 : |T.pl.Tstar| = T.pl.Tstar := abs_of_pos hTpos
    simp only [CbaseRT_eq, CbaseR, ← e1, ← e2, ← e3, ← e4, hab1, hab2]
    simp only [hCst, hFbθ, hFbΩ, hDall, hBdef]
    ring
  intro t htI
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, t < T.pl.t k₀ := by
    have := htI.2; unfold Tower.TowerData.Tstar at this; exact (lt_ciSup_iff hbdd).1 this
  have hk₀1 : 1 ≤ k₀ := by
    rcases Nat.eq_zero_or_pos k₀ with h | h
    · rw [h, ht0] at hk₀; linarith [htI.1]
    · exact h
  set τ₁ : ℝ := T.pl.t (k₀ + 1)
  have htτ : t < τ₁ := hk₀.trans (hSF.t_strictMono (Nat.lt_succ_self k₀))
  have hτpos : 0 < τ₁ := lt_of_le_of_lt htI.1 htτ
  have h12 : τ₁ < T.pl.t (k₀ + 2) := hSF.t_strictMono (by omega)
  have htIcc : t ∈ Icc 0 τ₁ := ⟨htI.1, htτ.le⟩
  have hψs : ContDiffOn ℝ ∞ T.pl.ψ (Icc 0 τ₁) := by
    obtain ⟨hD', hrun⟩ := hT.run k₀ hk₀1; exact hrun.smooth
  have hxcs : ContDiffOn ℝ ∞ T.xc (Icc 0 (T.pl.t (k₀ + 2))) := hxc (k₀ + 1)
  have hxcs₁ : ContDiffOn ℝ ∞ T.xc (Icc 0 τ₁) := hxcs.mono (Icc_subset_Icc le_rfl h12.le)
  obtain ⟨_, hdC, hd'⟩ := timeReg_zero_base_ring_s_cyl_8_aux_dphase T hτpos h12 hψs hxcs
  set dph : ℝ → ℝ := fun s ↦ T.basePhaseOff s - inner ℝ (frameE2 (T.pl.ψ s)) (T.xc s)
  have hsetψ : ∀ l, iteratedDerivWithin l T.pl.ψ (Icc 0 τ₁) t =
      iteratedDerivWithin l T.pl.ψ (Ici 0) t :=
    fun l ↦ Analysis.iteratedDerivWithin_Icc_eq_Ici T.pl.ψ τ₁ t htτ l
  have hsetx : ∀ l, iteratedDerivWithin l T.xc (Icc 0 τ₁) t =
      iteratedDerivWithin l T.xc (Ici 0) t :=
    fun l ↦ rowConst_aux_setv T.xc τ₁ t htτ l
  have hψr : ∀ l, 1 ≤ l → l ≤ n → |iteratedDerivWithin l T.pl.ψ (Icc 0 τ₁) t| ≤ D ^ l := by
    intro l hl1 hl
    rw [hsetψ]
    refine (hΨ l (by omega) t htI).trans ?_
    exact le_self_pow₀ hD1 (by omega)
  have hxr : ∀ l ≤ n, ‖iteratedFDerivWithin ℝ l T.xc (Icc 0 τ₁) t‖ ≤ Xb := by
    intro l hl
    rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, hsetx]
    exact hX l (by omega) t htI
  have hdr : ∀ i, 1 ≤ i → i ≤ n → |iteratedDerivWithin i dph (Icc 0 τ₁) t| ≤
      4 ^ i * (i.factorial : ℝ) * D ^ (2 * i) * Xb := by
    intro i hi1 hin
    obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h := timeReg_zero_base_ring_s_cyl_8_aux_drows hτpos T.pl.ψ dph T.xc hψs hxcs₁ m D Xb
        hD1 hX0 t htIcc
      (fun l hl1 hlm ↦ hψr l hl1 (by omega)) (fun l hl ↦ hxr l (by omega)) hd'
    exact h i hi1 (by omega)
  have hψD : ∀ i, 1 ≤ i → i ≤ n → |iteratedDerivWithin i T.pl.ψ (Icc 0 τ₁) t| ≤ Dall ^ i :=
    fun i hi1 hin ↦
    (hψr i hi1 hin).trans (pow_le_pow_left₀ hD0 hDDall i)
  have hdD : ∀ i, 1 ≤ i → i ≤ n → |iteratedDerivWithin i dph (Icc 0 τ₁) t| ≤ Dall ^ i := by
    intro i hi1 hin
    refine (hdr i hi1 hin).trans ?_
    have hfac : (i.factorial : ℝ) ≤ ((n).factorial : ℝ) := by exact_mod_cast Nat.factorial_le hin
    have hA0 : 0 ≤ (4 : ℝ) ^ i * D ^ (2 * i) := by positivity
    have hfX : (i.factorial : ℝ) * Xb ≤ ((n).factorial : ℝ) * (Xb + 1) :=
      mul_le_mul hfac (by linarith) hX0 (by positivity)
    have h1 : (4 : ℝ) ^ i * (i.factorial : ℝ) * D ^ (2 * i) * Xb ≤
        ((4 : ℝ) ^ i * D ^ (2 * i)) * (((n).factorial : ℝ) * (Xb + 1)) := by
      have := mul_le_mul_of_nonneg_left hfX hA0
      calc (4 : ℝ) ^ i * (i.factorial : ℝ) * D ^ (2 * i) * Xb =
            ((4 : ℝ) ^ i * D ^ (2 * i)) * ((i.factorial : ℝ) * Xb) := by ring
        _ ≤ ((4 : ℝ) ^ i * D ^ (2 * i)) * (((n).factorial : ℝ) * (Xb + 1)) := this
    refine h1.trans ?_
    have hc1 : (1 : ℝ) ≤ ((n).factorial : ℝ) * (Xb + 1) := by nlinarith
    have h4D : (4 : ℝ) ^ i * D ^ (2 * i) = (4 * D ^ 2) ^ i := by rw [mul_pow, ← pow_mul]
    rw [h4D]
    calc (4 * D ^ 2) ^ i * (((n).factorial : ℝ) * (Xb + 1)) ≤
          (4 * D ^ 2) ^ i * (((n).factorial : ℝ) * (Xb + 1)) ^ i :=
          mul_le_mul_of_nonneg_left (le_self_pow₀ hc1 (by omega)) (by positivity)
      _ = Dall ^ i := by rw [← mul_pow, hDall]; ring
  have hxD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedDerivWithin i T.xc (Icc 0 τ₁) t‖ ≤ Dall ^ i :=
    fun i hi1 hin ↦ by
    have h := hxr i hin
    rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin] at h
    exact (h.trans hXDall).trans (le_self_pow₀ hDall1 (by omega))
  have hFθ : ∀ i ≤ n, |iteratedDerivWithin i (fun _ : ℝ ↦ T.pl.base.Theta0) (Icc 0 τ₁) t| ≤
      Fbθ := by
    intro i hi
    rcases i with _ | i
    · simp [hFbθ]
    · rw [iteratedDerivWithin_const]; simp [hFbθ]
  obtain ⟨hOmC, hOmr⟩ := timeReg_zero_base_ring_s_cyl_8_aux_Om0rows T hτpos hψs n D B hD1 hκA t
      htIcc (hOmB t htI)
    (fun i hi1 hin ↦ hψr i hi1 hin)
  have hfΩC : ContDiffOn ℝ ∞ (fun s ↦ T.pl.Om0 s / T.pl.base.N0 ^ 2) (Icc 0 τ₁) := hOmC.div_const _
  have hFΩ : ∀ i ≤ n, |iteratedDerivWithin i (fun s ↦ T.pl.Om0 s / T.pl.base.N0 ^ 2) (Icc 0 τ₁) t| ≤
      FbΩ := by
    intro i hi
    have hU : UniqueDiffOn ℝ (Icc 0 τ₁) := uniqueDiffOn_Icc hτpos
    rw [show (fun s ↦ T.pl.Om0 s / T.pl.base.N0 ^ 2) = fun s ↦
        (T.pl.base.N0 ^ 2)⁻¹ * T.pl.Om0 s from funext fun s ↦ by ring,
      iteratedDerivWithin_const_mul htIcc hU _ ((hOmC t htIcc).of_le (by exact_mod_cast le_top)),
        abs_mul,
      abs_of_nonneg (by positivity), hFbΩ, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hOmr i hi) (by positivity)
  have hidθ : ∀ s ∈ Icc 0 τ₁, ∀ y : R2, T.pl.θL 0 s y =
      (fun _ : ℝ ↦ T.pl.base.Theta0) s *
        Gθ ((T.pl.ψ s) • (e 0 : R2) + (dph s) • (e 1 : R2), y + T.xc s) := fun s hs y ↦
    timeReg_zero_base_ring_s_pot_3_aux_θ_ident T hB s hs.1 y
  have hidu : ∀ i : Fin 2, ∀ s ∈ Icc 0 τ₁, ∀ y : R2, T.pl.uL 0 s y i =
      (fun s ↦ T.pl.Om0 s / T.pl.base.N0 ^ 2) s * (fun q ↦ GU q i) ((T.pl.ψ s) • (e 0 : R2) +
        (dph s) • (e 1 : R2), y + T.xc s) := by
    intro i s hs y
    have h := (timeReg_zero_base_ring_s_pot_3_aux_uω_ident T hB s hs.1 y).1
    rw [h]; rfl
  have hidω : ∀ s ∈ Icc 0 τ₁, ∀ y : R2, T.pl.omL 0 s y =
      (fun s ↦ T.pl.Om0 s / T.pl.base.N0 ^ 2) s *
        Gω ((T.pl.ψ s) • (e 0 : R2) + (dph s) • (e 1 : R2), y + T.xc s) := fun s hs y ↦
    (timeReg_zero_base_ring_s_pot_3_aux_uω_ident T hB s hs.1 y).2
  have Rθ := timeReg_zero_base_ring_s_cyl_8_aux_field Gθ hGθs k n Cθ hCθ0 hCθ hτpos T.pl.ψ dph
      (fun _ ↦ T.pl.base.Theta0) T.xc
    hψs hdC contDiffOn_const hxcs₁ Dall Fbθ hDall1 (abs_nonneg _) t htIcc hψD hdD hxD hFθ _ hidθ
  have Rω := timeReg_zero_base_ring_s_cyl_8_aux_field Gω hGωs k n Cω hCω0 hCω hτpos
      T.pl.ψ dph _ T.xc
    hψs hdC hfΩC hxcs₁ Dall FbΩ hDall1 hFbΩ0 t htIcc hψD hdD hxD hFΩ _ hidω
  have Ru0 := timeReg_zero_base_ring_s_cyl_8_aux_field (fun q ↦ GU q 0) (hGUs 0) k n Cu0 hCu00 hCu0
      hτpos T.pl.ψ dph _ T.xc
    hψs hdC hfΩC hxcs₁ Dall FbΩ hDall1 hFbΩ0 t htIcc hψD hdD hxD hFΩ
      (fun s y ↦ T.pl.uL 0 s y 0) (hidu 0)
  have Ru1 := timeReg_zero_base_ring_s_cyl_8_aux_field (fun q ↦ GU q 1) (hGUs 1) k n Cu1 hCu10 hCu1
      hτpos T.pl.ψ dph _ T.xc
    hψs hdC hfΩC hxcs₁ Dall FbΩ hDall1 hFbΩ0 t htIcc hψD hdD hxD hFΩ
      (fun s y ↦ T.pl.uL 0 s y 1) (hidu 1)
  have htIn0 : T.pl.tIn 0 = 0 := by change T.pl.t (0 - 1) = 0; simpa using ht0
  have hcut : ∀ (F : ℝ → R2 → ℝ),
      SolutionConstruction.Designed.dtj n (fun τ' y ↦ if T.pl.tIn 0 ≤ τ' then F τ' y else 0) t =
      fun y ↦ iteratedDerivWithin n (fun s ↦ F s y) (Icc 0 τ₁) t := by
    intro F; funext y
    change iteratedDerivWithin n (fun τ' ↦ if T.pl.tIn 0 ≤ τ' then F τ' y else 0) (Ici 0) t = _
    rw [Analysis.iteratedDerivWithin_Icc_eq_Ici (fun s ↦ F s y) τ₁ t htτ n]
    apply iteratedDerivWithin_congr _ (mem_Ici.2 htI.1)
    intro s hs
    change (if T.pl.tIn 0 ≤ s then F s y else 0) = F s y
    rw [ite_eq_left (by rw [htIn0]; exact hs)]
  set S : ℝ := Fbθ * Cθ + FbΩ * Cω + FbΩ * Cu0 + FbΩ * Cu1 with hS
  have hp1 : 0 ≤ Fbθ * Cθ := by positivity
  have hp2 : 0 ≤ FbΩ * Cω := by positivity
  have hp3 : 0 ≤ FbΩ * Cu0 := by positivity
  have hp4 : 0 ≤ FbΩ * Cu1 := by positivity
  have hle : ∀ (Fb Cw : ℝ), Fb * Cw ≤ S →
      2 ^ n * Fb * ((n.factorial : ℝ) * Cw * (2 * Dall) ^ n) ≤ Cst * S := by
    intro Fb Cw h
    calc 2 ^ n * Fb * ((n.factorial : ℝ) * Cw * (2 * Dall) ^ n) =
          Cst * (Fb * Cw) := by rw [hCst]; ring
      _ ≤ Cst * S := mul_le_mul_of_nonneg_left h hCst0
  refine ⟨le_trans ?_ (ENNReal.ofReal_le_ofReal hCeq), le_trans ?_ (ENNReal.ofReal_le_ofReal hCeq),
    fun i ↦ le_trans ?_ (ENNReal.ofReal_le_ofReal hCeq)⟩
  · rw [hcut]
    apply Analysis.cnorm_le_of_forall_le
    intro w hw x
    exact (Rθ w hw x).trans (hle _ _ (by rw [hS]; linarith))
  · rw [hcut]
    apply Analysis.cnorm_le_of_forall_le
    intro w hw x
    exact (Rω w hw x).trans (hle _ _ (by rw [hS]; linarith))
  · refine ((Analysis.cnormOn_mono_set (subset_univ _) k _).trans ?_)
    rw [Analysis.cnormOn_univ, hcut (fun τ' y ↦ T.pl.uL 0 τ' y i)]
    apply Analysis.cnorm_le_of_forall_le
    intro w hw x
    fin_cases i
    · exact (Ru0 w hw x).trans (hle _ _ (by rw [hS]; linarith))
    · exact (Ru1 w hw x).trans (hle _ _ (by rw [hS]; linarith))

/-- Time rows of the base layer: every `j'`-th time derivative of the cut-off base swirl, vorticity
and velocity is bounded in `C^k` by `CbaseRT`, the velocity on the half-plane near the centre. -/
theorem timeReg_succ_base_ring (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (j : ℕ)
    (Ψ X : ℕ → ℝ)
    (hctrl : ∀ j' ≤ j + 1, ∀ t ∈ Ico 0 T.pl.Tstar, |iteratedDerivWithin j' T.pl.ψ (Ici 0) t| ≤ Ψ j')
    (hxc : ∀ k, ContDiffOn ℝ ∞ T.xc (Icc 0 (T.pl.t (k + 1))))
    (hxcRows : ∀ j' ≤ j + 1, ∀ t ∈ Ico 0 T.pl.Tstar,
      ‖iteratedDerivWithin j' T.xc (Ici 0) t‖ ≤ X j') :
    ∀ j' ≤ j + 1, ∀ k : ℕ, ∀ t ∈ Ico 0 T.pl.Tstar,
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.θL 0 τ y else 0) t) ≤
        ENNReal.ofReal (CbaseRT Pr g b κc T Ψ X j' k) ∧
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.omL 0 τ y else 0) t) ≤
        ENNReal.ofReal (CbaseRT Pr g b κc T Ψ X j' k) ∧
      ∀ i : Fin 2, Analysis.cnormOn (Layer.halfPlaneN g (T.xc t) ∩
        Ring3D.halfPlane (3 * g.r₀ / 4)) k
        (SolutionConstruction.Designed.dtj j' (fun τ y ↦
          if T.pl.tIn 0 ≤ τ then T.pl.uL 0 τ y i else 0) t) ≤
          ENNReal.ofReal (CbaseRT Pr g b κc T Ψ X j' k) := by
  intro n hn k
  exact timeReg_zero_base_ring_s_cyl_8_aux_core NStar Cr Cg K hK χ₀ hχ η T hT n k Ψ X
    (fun j' hj' ↦ hctrl j' (by omega)) hxc (fun j' hj' ↦ hxcRows j' (by omega))

/-- The velocity gradient error of layer `m` at its node is the gradient of the recipe velocity at
the node plus the recipe shear rotation. -/
theorem timeReg_layer_ring_s_pot_12_aux_siteIdent (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (m : ℕ) (hm : 1 ≤ m) (k₁ : ℕ) (hk₁ : m ≤ k₁) (t' : ℝ) (ht' : t' ∈ T.pl.I k₁)
    (hAf : (T.nbg m t').Aflat = T.pl.Aflat4 m) :
    ∃ R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t'), T.IsKinOnRing m t' R ∧
    Layer.AmpBound (T.pl.P m) R ∧
      (∃ K₄ : Layer.S4Const, Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β) ∧
        Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄) ∧
      (∃ ε : ℝ, ε ≤ 1e-5 ∧ Layer.DressHyp R ε) ∧
      (T.nbg m t').tIn = T.pl.tIn m ∧ (T.nbg m t').τ = t' ∧ T.pl.N m = (T.pl.P m).N ∧
      T.pl.nu m = (T.nbg m t').nu κc (T.pl.P m).N ∧
      (T.pl.t m ≤ t' → Layer.sigmaNext κc Pr (T.pl.P m) R (T.pl.N (m - 1))
        (T.pl.t m) = T.pl.sigmaFlat m) ∧
      ∀ s ∈ Icc (T.pl.tIn m) t',
        (∀ x, T.pl.uL m s x = Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀
          s (x - T.nodeRel m s)) ∧
        (∀ x, T.pl.θL m s x = Layer.gamLayer Pr (T.pl.P m) R (T.pl.N (m - 1))
          s (x - T.nodeRel m s)) ∧
        SolutionConstruction.Reg.siteD T.pl m s =
          fderiv ℝ (Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ s)
          (-T.nodeRel m s) ∧
        SolutionConstruction.Reg.siteG T.pl m s =
          (pd 0 (Layer.gamLayer Pr (T.pl.P m) R (T.pl.N (m - 1)) s) (-T.nodeRel m s)) • e 0 +
            (pd 1 (Layer.gamLayer Pr (T.pl.P m) R (T.pl.N (m - 1)) s) (-T.nodeRel m s)) • e 1 ∧
        T.pl.Agrad m s = R.Agrad (T.pl.P m).N (Layer.ramp Pr (T.nbg m t') (T.pl.N (m - 1)))
          (T.pl.P m).thetaSeed s ∧
        T.pl.Omega m s = Tower.TowerData.sgnAmp * Real.exp (-(T.nbg m t').imu s) *
            R.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m t') (T.pl.N (m - 1)))
              (T.pl.P m).thetaSeed s ∧
        T.pl.Theta m s = Tower.TowerData.sgnAmp *
          R.Theta (Layer.ramp Pr (T.nbg m t') (T.pl.N (m - 1)))
          (T.pl.P m).thetaSeed s ∧
        R.xi (T.pl.P m).N s = T.pl.xi m s ∧
        T.pl.Theta m s • T.pl.xi m s =
          -(R.Theta (Layer.ramp Pr (T.nbg m t') (T.pl.N (m - 1))) (T.pl.P m).thetaSeed
            s • R.xi (T.pl.P m).N s) ∧
        (T.conjFactor m s = Real.exp ((T.nbg m t').imu s) →
          T.conjFactor m s * T.pl.Omega m s =
            -R.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m t') (T.pl.N (m - 1)))
            (T.pl.P m).thetaSeed s ∧
          SolutionConstruction.Reg.siteD T.pl m s - (T.conjFactor m s * T.pl.Omega m s) •
            Layer.shearCLM (T.pl.xi m s) =
            fderiv ℝ (Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ s) (-T.nodeRel m s) +
              R.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m t') (T.pl.N (m - 1)))
                (T.pl.P m).thetaSeed
                s • Layer.shearCLM (R.xi (T.pl.P m).N s)) := by
  have hm0 : m ≠ 0 := by omega
  have hk1 : 1 ≤ k₁ := hm.trans hk₁
  obtain ⟨-, -, hst, -, hsz⟩ := hT.older k₁ hk1 t' ht' m hm hk₁
  obtain ⟨R, hKin, hAmp, Kc, hH, hGl, ε, hε, hDr⟩ := hst
  obtain ⟨R', hKin', tv, -, -, -, hθL', -, huL', -⟩ := hsz
  have hcg := Tower.layerR_congr_of_isKinOnRing K T m t' (T.pl.N (m - 1)) χ₀ R R' hKin hKin'
  have huL : ∀ s ∈ Icc (T.pl.tIn m) t', ∀ x,
      T.pl.uL m s x = Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ s (x - T.nodeRel m s) := by
    grind
  have hθL : ∀ s ∈ Icc (T.pl.tIn m) t', ∀ x,
      T.pl.θL m s x = Layer.gamLayer Pr (T.pl.P m) R (T.pl.N (m - 1)) s (x - T.nodeRel m s) := by
    grind
  have hN : T.pl.N m = (T.pl.P m).N := by unfold Tower.TowerData.N; rw [ite_eq_right hm0]
  have hramp : ∀ s, Layer.ramp Pr (T.nbg m t') (T.pl.N (m - 1)) s = T.pl.ramp m s := fun s ↦ rfl
  have hxi : ∀ s ∈ Icc (T.pl.tIn m) t', R.xi (T.pl.P m).N s = T.pl.xi m s := by
    intro s hs
    unfold Layer.NodeRecipeKin.xi Tower.TowerData.xi
    rw [hKin.xiN_eq s hs, hN]
  have hTh : ∀ s ∈ Icc (T.pl.tIn m) t',
      T.pl.Theta m s = Tower.TowerData.sgnAmp *
        R.Theta (Layer.ramp Pr (T.nbg m t') (T.pl.N (m - 1)))
        (T.pl.P m).thetaSeed s := by
    intro s hs
    unfold Tower.TowerData.Theta Layer.NodeRecipeKin.Theta
    rw [ite_eq_right hm0, (K0h_growth_eq T m t' R hKin s hs).1, hramp]
  have hnu : (T.nbg m t').nu κc (T.pl.P m).N = T.pl.nu m := by
    unfold Layer.Background.nu Tower.TowerData.nu
    rw [hN]
    show (T.pl.P m).N * Real.sqrt (κc / (T.nbg m t').Aflat) =
        (T.pl.P m).N * Real.sqrt (κc / T.pl.Aflat4 m)
    rw [hAf]
  have hOm : ∀ s ∈ Icc (T.pl.tIn m) t',
      T.pl.Omega m s = Tower.TowerData.sgnAmp * Real.exp (-(T.nbg m t').imu s) *
        R.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m t') (T.pl.N (m - 1)))
          (T.pl.P m).thetaSeed s := by
    intro s hs
    unfold Tower.TowerData.Omega Layer.NodeRecipeKin.Omega
    rw [ite_eq_right hm0, (K0h_growth_eq T m t' R hKin s hs).2, hramp, hnu]
    unfold Layer.NodeRecipeKin.whatDc
    ring
  have hAg : ∀ s ∈ Icc (T.pl.tIn m) t',
      T.pl.Agrad m s = R.Agrad (T.pl.P m).N (Layer.ramp Pr (T.nbg m t') (T.pl.N (m - 1)))
        (T.pl.P m).thetaSeed s := by
    intro s hs
    unfold Tower.TowerData.Agrad Layer.NodeRecipeKin.Agrad
    rw [hTh s hs, hxi s hs, abs_mul]
    simp [Tower.TowerData.sgnAmp]
  have hsig : T.pl.t m ≤ t' → Layer.sigmaNext κc Pr (T.pl.P m) R (T.pl.N (m - 1)) (T.pl.t m) =
      T.pl.sigmaFlat m := by
    intro htm
    have hs : T.pl.t m ∈ Icc (T.pl.tIn m) t' := by
      refine ⟨?_, htm⟩
      have := (hT.state m hm).1.t_mono
      change T.pl.t (m - 1) ≤ T.pl.t m
      exact (this.le_iff_le (by simp) (by simp)).2 (by omega)
    unfold Layer.sigmaNext Tower.TowerData.sigmaFlat Tower.TowerData.Aflat
    rw [← hAg (T.pl.t m) hs]
  have hsiteD : ∀ s ∈ Icc (T.pl.tIn m) t',
      SolutionConstruction.Reg.siteD T.pl m s =
        fderiv ℝ (Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ s)
        (-T.nodeRel m s) := by
    intro s hs
    have hfun : T.pl.uL m s = fun x ↦
        Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ s (x - T.nodeRel m s) :=
          funext (huL s hs)
    unfold SolutionConstruction.Reg.siteD
    rw [hfun, fderiv_comp_sub, zero_sub]
  have hsiteG : ∀ s ∈ Icc (T.pl.tIn m) t',
      SolutionConstruction.Reg.siteG T.pl m s =
        (pd 0 (Layer.gamLayer Pr (T.pl.P m) R (T.pl.N (m - 1)) s) (-T.nodeRel m s)) • e 0 +
        (pd 1 (Layer.gamLayer Pr (T.pl.P m) R (T.pl.N (m - 1)) s) (-T.nodeRel m s)) • e 1 := by
    intro s hs
    have hfun : T.pl.θL m s = fun x ↦
        Layer.gamLayer Pr (T.pl.P m) R (T.pl.N (m - 1)) s (x - T.nodeRel m s) := funext (hθL s hs)
    unfold SolutionConstruction.Reg.siteG Layer.siteGrad pd
    rw [hfun, fderiv_comp_sub, zero_sub]
  refine ⟨R, hKin, hAmp, ⟨Kc, hH, hGl⟩, ⟨ε, hε, hDr⟩, rfl, rfl, hN, hnu.symm, hsig, fun s hs ↦ ?_⟩
  refine ⟨huL s hs, hθL s hs, hsiteD s hs, hsiteG s hs, hAg s hs, hOm s hs,
      hTh s hs, hxi s hs, ?_, ?_⟩
  · rw [hTh s hs, hxi s hs]; simp [Tower.TowerData.sgnAmp, neg_smul]
  · intro hconj
    have hcO : T.conjFactor m s * T.pl.Omega m s =
        -R.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m t') (T.pl.N (m - 1)))
          (T.pl.P m).thetaSeed s := by
      rw [hOm s hs, hconj]
      have : Real.exp ((T.nbg m t').imu s) * Real.exp (-(T.nbg m t').imu s) = 1 := by cas
      simp only [Tower.TowerData.sgnAmp]
      calc Real.exp ((T.nbg m t').imu s) * (-1 * Real.exp (-(T.nbg m t').imu s) * R.Omega _ _ _ s)
          = -(Real.exp ((T.nbg m t').imu s) * Real.exp (-(T.nbg m t').imu s)) *
            R.Omega _ _ _ s := by ring
        _ = _ := by rw [this]; ring
    refine ⟨hcO, ?_⟩
    rw [hsiteD s hs, hcO, ← hxi s hs]
    ext v
    simp [sub_neg_eq_add, neg_smul]

/-- On the manoeuvre window `|Theta| = growth θ_seed` and `A_grad = growth θ_seed |ξ|` for layer
`m`. -/
theorem timeReg_layer_ring_s_pot_12_aux_siteIdent2 (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (n m : ℕ) (hm : 1 ≤ m) (t' : ℝ) (L : ℝ)
    (hbgm : ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
      T.IsKinOnRing m t' R →
      Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β) →
      Layer.AmpBound (T.pl.P m) R →
      Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ → T.pl.N (m - 1) ≤ K₄.P →
      Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m t') K₄ n L)
    (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (hKin : T.IsKinOnRing m t' R)
    (K₄ : Layer.S4Const)
    (hH : Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β))
    (hAmp : Layer.AmpBound (T.pl.P m) R)
    (hGl : Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄) :
    ∃ K₅ : Layer.S4Const, Layer.RecipeHyp (T.pl.P m) R K₅ (T.pl.N (m - 1)) (Cr (T.pl.P m).β) ∧
      Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₅ ∧ T.pl.N (m - 1) ≤ K₅.P ∧
      Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m t') K₅ n L ∧ T.pl.N (m - 1) ≤ L ∧
      (T.nbg m t').tIn + (T.pl.N (m - 1))⁻¹ ≤ T.pl.manStart (m + 1) ∧
      T.pl.t m < T.pl.manStart (m + 1) ∧ T.pl.manStart (m + 1) < T.pl.t (m + 1) ∧
      (∀ s ∈ Icc (T.pl.manStart (m + 1)) t', |T.pl.Theta m s| = R.growth s * (T.pl.P m).thetaSeed) ∧
      (∀ s ∈ Icc (T.pl.manStart (m + 1)) t', T.pl.Agrad m s =
        R.growth s * (T.pl.P m).thetaSeed * ‖R.xi (T.pl.P m).N s‖) := by
  have hm0 : m ≠ 0 := by omega
  have hN : T.pl.N m = (T.pl.P m).N := by unfold Tower.TowerData.N; rw [ite_eq_right hm0]
  obtain ⟨K₅, _, -, -, -, hH5, hGl5, hNP⟩ :=
    timeReg_layer_ampRows_ring_s_pot_12_aux_kinConstRaise R K₄ (T.pl.N (m - 1))
      (Cr (T.pl.P m).β) hH hGl
  have hBg := hbgm R K₅ hKin hH5 hAmp hGl5 hNP
  have hNL : T.pl.N (m - 1) ≤ L := hNP.trans hBg.planar.P_le
  have hred : ∀ k, 1 ≤ k → T.StateRed Cg k := fun k hk ↦ (hT.state k hk).1
  have hman := (hred (m + 1) (by omega)).man_mem (m + 1) (by omega) le_rfl
  simp only [Nat.add_sub_cancel] at hman
  have hrampend : T.pl.tIn m + (T.pl.N (m - 1))⁻¹ ≤ T.pl.t m := (hred m hm).ramp_end m hm le_rfl
  have hwin : (T.nbg m t').tIn + (T.pl.N (m - 1))⁻¹ ≤ T.pl.manStart (m + 1) := by
    change T.pl.tIn m + (T.pl.N (m - 1))⁻¹ ≤ T.pl.manStart (m + 1); linarith [hman.1]
  have hmono := (staircase_facts_ring NStar Cr Cg T hT).t_strictMono.monotone
  have htIn_le : T.pl.tIn m ≤ T.pl.manStart (m + 1) := by
    have : T.pl.tIn m ≤ T.pl.t m := by
      change T.pl.t (m - 1) ≤ T.pl.t m; exact hmono (Nat.sub_le m 1)
    linarith [hman.1]
  have hNprev : 1 ≤ T.pl.N (m - 1) := hH.gauge.Nprev.1
  have hTheta : ∀ s ∈ Icc (T.pl.manStart (m + 1)) t', |T.pl.Theta m s| =
      R.growth s * (T.pl.P m).thetaSeed := by
    intro s hs
    have hsE : s ∈ Icc (T.pl.tIn m) t' := ⟨htIn_le.trans hs.1, hs.2⟩
    have hramp1 : Layer.ramp Pr (T.nbg m t') (T.pl.N (m - 1)) s = 1 := by
      change Pr.wb (T.pl.N (m - 1) * (s - T.pl.tIn m)) = 1
      apply Pr.hw.one
      have h1 : (T.pl.N (m - 1))⁻¹ ≤ s - T.pl.tIn m := by grind
      have hNpos : 0 < T.pl.N (m - 1) := lt_of_lt_of_le zero_lt_one hNprev
      calc (1 : ℝ) = T.pl.N (m - 1) * (T.pl.N (m - 1))⁻¹ := (mul_inv_cancel₀ hNpos.ne').symm
        _ ≤ T.pl.N (m - 1) * (s - T.pl.tIn m) := mul_le_mul_of_nonneg_left h1 hNpos.le
    have hTh : T.pl.Theta m s =
        Tower.TowerData.sgnAmp * R.Theta (Layer.ramp Pr (T.nbg m t') (T.pl.N (m - 1)))
        (T.pl.P m).thetaSeed s := by
      unfold Tower.TowerData.Theta Layer.NodeRecipeKin.Theta
      rw [ite_eq_right hm0, (K0h_growth_eq T m t' R hKin s hsE).1]
      rfl
    have hg0 : 0 ≤ R.growth s := (hAmp s hsE).1
    have hθ0 : 0 ≤ (T.pl.P m).thetaSeed := (T.pl.P m).thetaSeed_pos.le
    rw [hTh]
    unfold Layer.NodeRecipeKin.Theta
    rw [hramp1, Tower.TowerData.sgnAmp]
    rw [show (-1 : ℝ) * (1 * (T.pl.P m).thetaSeed * R.growth s) =
        -((T.pl.P m).thetaSeed * R.growth s) by ring,
      abs_neg, abs_of_nonneg (mul_nonneg hθ0 hg0), mul_comm]
  have hAgrad : ∀ s ∈ Icc (T.pl.manStart (m + 1)) t', T.pl.Agrad m s =
      R.growth s * (T.pl.P m).thetaSeed * ‖R.xi (T.pl.P m).N s‖ := by
    intro s hs
    have hsE : s ∈ Icc (T.pl.tIn m) t' := ⟨htIn_le.trans hs.1, hs.2⟩
    have hxi : R.xi (T.pl.P m).N s = T.pl.xi m s := by
      unfold Layer.NodeRecipeKin.xi Tower.TowerData.xi
      rw [hKin.xiN_eq s hsE, hN]
    unfold Tower.TowerData.Agrad
    rw [hTheta s hs, hxi]
  exact ⟨K₅, hH5, hGl5, hNP, hBg, hNL, hwin, hman.1, hman.2, hTheta, hAgrad⟩

/-- The derivative at a point of a jointly smooth vector family is smooth in time. -/
theorem timeReg_layer_ring_s_pot_12_aux_fderivSlice {a b : ℝ} (hab : a < b) {U : Set R2}
    (hU : IsOpen U) {x₀ : R2} (hx₀ : x₀ ∈ U)
    (F : ℝ → R2 → R2) (hF : ∀ i : Fin 2,
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2 i) (Icc a b ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun s ↦ fderiv ℝ (F s) x₀) (Icc a b) :=
  contDiffOn_fderiv_slice hab hU hx₀ F (contDiffOn_euclidean.2 hF)

end SolutionConstruction
end Ring
end EulerBlowup
