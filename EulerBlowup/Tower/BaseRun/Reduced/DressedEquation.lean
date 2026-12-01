/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates.CovectorRates
import EulerBlowup.Evolution.PDE.Interface
import Mathlib.Analysis.Calculus.Deriv.Prod

public import EulerBlowup.Tower.BaseRun.RunFacts
import CAS.CEGA

/-!
# The reduced equation of the base stage

When the budgets on the stretching rate, the buoyancy error, the level and the velocity gradient
are small, the reduced state of a base run solves the dressed equation (`base_reduced_ring`). The
proof writes the wave vector in the steering frame (`base_reduced_ring_s_lit3_4_aux_coords`),
derives the slope equation with its error (`base_reduced_ring_s_lit3_4_aux_crow_bound`), and
reads the recipe of layer 1 on the base stage (`base_reduced_ring_s_lit3_4_aux_habreads`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff

namespace EulerBlowup.Ring.Tower
open BoussinesqBlowup

open BoussinesqBlowup.Layer BoussinesqBlowup.Tower EulerBlowup.Ring

/-- A function bounded by `A` on `[a, b]` has a `C¹` extension to the line bounded by
`A + δ(|f'(a)| + |f'(b)|)`. -/
private theorem base_reduced_ring_s_lit3_4_aux_ext (f f' : ℝ → ℝ) (a b A δ : ℝ)
    (hab : a < b) (hδ : 0 < δ)
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x) (hf' : ContinuousOn f' (Icc a b))
    (hA : ∀ x ∈ Icc a b, |f x| ≤ A) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 1 g ∧ (∀ x ∈ Icc a b, g x = f x) ∧
    ∀ x, |g x| ≤ A + δ * (|f' a| + |f' b|) := by
  set cl : ℝ → ℝ := fun x ↦ max a (min x b) with hcl
  have hclmem : ∀ x, cl x ∈ Icc a b := fun x ↦
    ⟨le_max_left _ _, max_le hab.le (min_le_right _ _)⟩
  have hclid : ∀ x ∈ Icc a b, cl x = x := fun x hx ↦ by grind
  have hclc : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
  set F : ℝ → ℝ := fun x ↦ f (cl x) with hF
  set F' : ℝ → ℝ := fun x ↦ f' (cl x) with hF'
  have hFc : Continuous F :=
    ContinuousOn.comp_continuous (fun x hx ↦ (hf x hx).continuousWithinAt) hclc hclmem
  have hF'c : Continuous F' := hf'.comp_continuous hclc hclmem
  set φ : ℝ → ℝ := fun u ↦ δ * Real.sin (u / δ) with hφ
  have hφd : ∀ u, HasDerivAt φ (Real.cos (u / δ)) u := by
    intro u
    have h := ((hasDerivAt_id u).div_const δ).sin.const_mul δ
    refine h.congr_deriv ?_
    simp only [id]; field_simp
  have hφ0 : φ 0 = 0 := by simp [hφ]
  have hφb : ∀ u, |φ u| ≤ δ := fun u ↦ by
    rw [hφ]; simp only
    rw [abs_mul, abs_of_pos hδ]
    nlinarith [Real.abs_sin_le_one (u / δ), abs_nonneg (Real.sin (u / δ))]
  let g : ℝ → ℝ := fun x ↦ if x ≤
      a then f a + f' a * φ (x - a) else if x ≤ b then F x else f b + f' b * φ (x - b)
  let g' : ℝ → ℝ := fun x ↦
    if x ≤
      a then
      f' a * Real.cos ((x - a) / δ) else if x ≤ b then F' x else f' b * Real.cos ((x - b) / δ)
  have hga : ∀ x, x ≤ a → g x = f a + f' a * φ (x - a) := fun x hx ↦ by
    simp only [g, ite_eq_left hx]
  have hgm : ∀ x ∈ Icc a b, g x = f x := by grind
  have hgb : ∀ x, b ≤ x → g x = f b + f' b * φ (x - b) := by
    intro x hx
    rcases eq_or_lt_of_le hx with h | h
    · rw [← h]
      simp only [g, ite_eq_right (not_le.mpr hab), le_refl, ite_true, hF,
          hclid b ⟨hab.le, le_rfl⟩, sub_self, hφ0,
        mul_zero, add_zero]
    · simp only [g, ite_eq_right (not_le.mpr (hab.trans h)), ite_eq_right (not_le.mpr h)]
  have hφs : ∀ c x, HasDerivAt (fun y ↦ φ (y - c)) (Real.cos ((x - c) / δ)) x := by
    intro c x
    have h := (hφd (x - c)).comp x ((hasDerivAt_id x).sub_const c)
    simpa [Function.comp_def, mul_one] using h
  have hleft : ∀ x, HasDerivAt (fun y ↦ f a + f' a * φ (y - a))
      (f' a * Real.cos ((x - a) / δ)) x := fun x ↦
    ((hφs a x).const_mul (f' a)).const_add (f a)
  have hright : ∀ x, HasDerivAt (fun y ↦ f b + f' b * φ (y - b))
      (f' b * Real.cos ((x - b) / δ)) x := fun x ↦
    ((hφs b x).const_mul (f' b)).const_add (f b)
  have hderiv : ∀ x, HasDerivAt g (g' x) x := by
    intro x
    rcases lt_trichotomy x a with hxa | hxa | hxa
    · have hg'x : g' x = f' a * Real.cos ((x - a) / δ) := by simp only [g', ite_eq_left hxa.le]
      rw [hg'x]
      refine (hleft x).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hxa] with y hy using hga y hy.le
    · subst hxa
      have hg'x : g' x = f' x := by
        simp only [g', le_refl, ite_true, sub_self, zero_div, Real.cos_zero, mul_one]
      rw [hg'x]
      have hl : HasDerivWithinAt g (f' x) (Iic x) x := by
        have h1 := (hleft x).hasDerivWithinAt (s := Iic x)
        simp only [sub_self, zero_div, Real.cos_zero, mul_one] at h1
        exact h1.congr (fun y hy ↦ hga y hy) (hga x le_rfl)
      have hr : HasDerivWithinAt g (f' x) (Icc x b) x :=
        (hf x ⟨le_rfl, hab.le⟩).congr (fun y hy ↦ hgm y hy) (hgm x ⟨le_rfl, hab.le⟩)
      have hu := hl.union hr
      rw [Iic_union_Icc_eq_Iic hab.le] at hu
      exact hu.hasDerivAt (Iic_mem_nhds hab)
    rcases lt_trichotomy x b with hxb | hxb | hxb
    · have hg'x : g' x = f' x := by grind
      rw [hg'x]
      have h1 := (hf x ⟨hxa.le, hxb.le⟩).hasDerivAt (Icc_mem_nhds hxa hxb)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hxa hxb] with y hy using hgm y ⟨hy.1.le, hy.2.le⟩
    · subst hxb
      have hg'x : g' x = f' x := by grind
      rw [hg'x]
      have hl : HasDerivWithinAt g (f' x) (Icc a x) x :=
        (hf x ⟨hxa.le, le_rfl⟩).congr (fun y hy ↦ hgm y hy) (hgm x ⟨hxa.le, le_rfl⟩)
      have hr : HasDerivWithinAt g (f' x) (Ici x) x := by
        have h1 := (hright x).hasDerivWithinAt (s := Ici x)
        simp only [sub_self, zero_div, Real.cos_zero, mul_one] at h1
        exact h1.congr (fun y hy ↦ hgb y hy) (hgb x le_rfl)
      have hu := hl.union hr
      rw [Icc_union_Ici_eq_Ici hxa.le] at hu
      exact hu.hasDerivAt (Ici_mem_nhds hxa)
    · have hg'x : g' x = f' b * Real.cos ((x - b) / δ) := by grind
      rw [hg'x]
      refine (hright x).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hxb] with y hy using hgb y hy.le
  have hg'c : Continuous g' := by
    refine Continuous.if_le ?_ ?_ continuous_id continuous_const ?_
    · exact continuous_const.mul
          (Real.continuous_cos.comp ((continuous_id.sub continuous_const).div_const δ))
    · refine Continuous.if_le hF'c ?_ continuous_id continuous_const ?_
      · exact continuous_const.mul
            (Real.continuous_cos.comp ((continuous_id.sub continuous_const).div_const δ))
      · intro x hx; simp only [hF', hx, hclid b ⟨hab.le, le_rfl⟩, sub_self, zero_div,
            Real.cos_zero, mul_one]
    · intro x hx
      subst hx
      simp only [sub_self, zero_div, Real.cos_zero, mul_one, ite_eq_left hab.le, hF',
          hclid x ⟨le_rfl, hab.le⟩]
  have hdg : deriv g = g' := funext fun x ↦ (hderiv x).deriv
  refine ⟨g, ?_, hgm, fun x ↦ ?_⟩
  · exact contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hderiv x).differentiableAt, by rw [hdg]; exact hg'c⟩
  · have hfa := hA a ⟨le_rfl, hab.le⟩
    have hfb := hA b ⟨hab.le, le_rfl⟩
    have hnn : 0 ≤ δ * (|f' a| + |f' b|) := by positivity
    by_cases hxa : x ≤ a
    · rw [hga x hxa]
      calc |f a + f' a * φ (x - a)| ≤ |f a| + |f' a| * |φ (x - a)| := by
            rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ A + |f' a| * δ := by gcongr; exact hφb _
        _ ≤ A + δ * (|f' a| + |f' b|) := by nlinarith [abs_nonneg (f' a), abs_nonneg (f' b)]
    by_cases hxb : x ≤ b
    · rw [hgm x ⟨(not_le.mp hxa).le, hxb⟩]
      exact (hA x ⟨(not_le.mp hxa).le, hxb⟩).trans (le_add_of_nonneg_right hnn)
    · rw [hgb x (not_le.mp hxb).le]
      calc |f b + f' b * φ (x - b)| ≤ |f b| + |f' b| * |φ (x - b)| := by
            rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ A + |f' b| * δ := by gcongr; exact hφb _
        _ ≤ A + δ * (|f' a| + |f' b|) := by nlinarith [abs_nonneg (f' a), abs_nonneg (f' b)]

/-- Coordinates of the wave vector in the steering frame: with level `ℓ` and slope `C`,
`ξ = ℓ (cos ψ - C sin ψ/ψ₀, sin ψ + C cos ψ/ψ₀)`, `‖ξ‖² = ℓ²(1 + (C/ψ₀)²)` and `⟪ξ, e₂^⊥⟫ = -ℓ`. -/
private theorem base_reduced_ring_s_lit3_4_aux_coords (ξ : R2) (ψ ψ₀ C ℓ : ℝ)
    (hψ₀ : ψ₀ ≠ 0) (hℓ0 : ℓ ≠ 0)
    (hlev : inner ℝ (perp ξ) (frameE2 ψ) = ℓ) (hC : C = ψ₀ * inner ℝ ξ (frameE2 ψ) / ℓ) :
    ξ 0 = ℓ * (Real.cos ψ - C / ψ₀ * Real.sin ψ) ∧ ξ 1 = ℓ * (Real.sin ψ + C / ψ₀ * Real.cos ψ) ∧
    ‖ξ‖ ^ 2 = ℓ ^ 2 * (1 + (C / ψ₀) ^ 2) ∧ inner ℝ ξ (perp (frameE2 ψ)) = -ℓ := by
  have hin : ∀ a b : R2, inner ℝ a b = a 0 * b 0 + a 1 * b 1 := fun a b ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [Fin.sum_univ_two, dotProduct]; ring
  have hP : ∀ v : R2, (perp v) 0 = -(v 1) ∧ (perp v) 1 = v 0 := fun v ↦ by
    constructor <;> simp [perp, e]
  have hf : (frameE2 ψ) 0 = -Real.sin ψ ∧ (frameE2 ψ) 1 = Real.cos ψ := by
    constructor <;> simp [frameE2, e]
  rw [hin, (hP ξ).1, (hP ξ).2, hf.1, hf.2] at hlev
  have hC' : ℓ * (C / ψ₀) = inner ℝ ξ (frameE2 ψ) := by rw [hC]; field_simp
  rw [hin, hf.1, hf.2] at hC'
  have hsc := Real.sin_sq_add_cos_sq ψ
  have h0 : ξ 0 = ℓ * (Real.cos ψ - C / ψ₀ * Real.sin ψ) := by grind
  have h1 : ξ 1 = ℓ * (Real.sin ψ + C / ψ₀ * Real.cos ψ) := by grind
  have hn : ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hin]; ring
  refine ⟨h0, h1, ?_, ?_⟩
  · rw [hn, h0, h1]; linear_combination (ℓ ^ 2 * (1 + (C / ψ₀) ^ 2)) * hsc
  · rw [hin, (hP _).1, (hP _).2, hf.1, hf.2]; linear_combination (-1 : ℝ) * hlev

/-- Frame identities for `D = d J + Ω ê^⊥⟨ê, ·⟩ + E`: the transported wave vector paired with the
frame gives the shear and error terms. -/
private theorem base_reduced_ring_s_lit3_4_aux_nl (ξ ê : R2) (d Om : ℝ) (E D : R2 →L[ℝ] R2)
    (hD : D = d • Tower.Jop + Om • ContinuousLinearMap.smulRight (innerSL ℝ ê) (perp ê) + E)
    (he : inner ℝ ê ê = 1) :
    inner ℝ (-(ContinuousLinearMap.adjoint D) ξ) ê + inner ℝ ξ (d • perp ê) =
      -Om * inner ℝ ξ (perp ê) - inner ℝ ξ (E ê) ∧
    inner ℝ (perp (-(ContinuousLinearMap.adjoint D) ξ)) ê + inner ℝ (perp ξ) (d • perp ê) =
      inner ℝ ξ (E (perp ê)) := by
  have hJ : ∀ v : R2, Tower.Jop v = perp v := BoussinesqBlowup.TowerEstimates.classM_rates_J_aux
  have hpp : ∀ a b : R2, inner ℝ (perp a) b = -inner ℝ a (perp b) := fun a b ↦ by
    have hin : ∀ a b : R2, inner ℝ a b = a 0 * b 0 + a 1 * b 1 := fun a b ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [Fin.sum_univ_two, dotProduct]; ring
    have hP : ∀ v : R2, (perp v) 0 = -(v 1) ∧ (perp v) 1 = v 0 := fun v ↦ by
      constructor <;> simp [perp, e]
    rw [hin, hin, (hP a).1, (hP a).2, (hP b).1, (hP b).2]; ring
  have hps : ∀ a : R2, inner ℝ a (perp a) = 0 := fun a ↦ by
    have := hpp a a
    have h2 : inner ℝ (perp a) a = inner ℝ a (perp a) := real_inner_comm _ _
    linarith
  have hperp2 : ∀ a : R2, perp (perp a) = -a := fun a ↦ by ext i; fin_cases i <;> simp [perp, e]
  have hadj : ∀ v : R2, inner ℝ (-(ContinuousLinearMap.adjoint D) ξ) v = -inner ℝ ξ (D v) :=
    fun v ↦ by
    rw [inner_neg_left, ContinuousLinearMap.adjoint_inner_left]
  have hDv : ∀ v : R2, D v = d • perp v + (Om * inner ℝ ê v) • perp ê + E v := fun v ↦ by
    rw [hD]; simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, hJ, smul_smul]
  constructor
  · rw [hadj, hDv]
    simp only [inner_add_right, inner_smul_right, he]
    ring
  · have h1 : inner ℝ (perp (-(ContinuousLinearMap.adjoint D) ξ)) ê =
        -inner ℝ (-(ContinuousLinearMap.adjoint D) ξ) (perp ê) := hpp _ _
    rw [h1, hadj, hDv]
    simp only [inner_add_right, inner_smul_right, hps ê, hperp2, inner_neg_right, hpp ξ (perp ê)]
    ring

/-- Derivative of the slope `ψ₀ n/ℓ` from the derivatives of the frame coordinates. -/
private theorem base_reduced_ring_s_lit3_4_aux_crow {n ℓ : ℝ → ℝ} {n' ℓ' : ℝ} {S : Set ℝ} {u : ℝ}
    (ψ₀ Om a b : ℝ)
    (hn : HasDerivWithinAt n n' S u) (hℓ : HasDerivWithinAt ℓ ℓ' S u) (hℓ0 : ℓ u ≠ 0)
    (hn' : n' = Om * ℓ u - a) (hℓ' : ℓ' = b) :
    HasDerivWithinAt (fun s ↦ ψ₀ * n s / ℓ s)
      (ψ₀ * Om - (ψ₀ * a + (ψ₀ * n u / ℓ u) * b) / ℓ u) S u := by
  have h := (hn.const_mul ψ₀).div hℓ hℓ0
  refine h.congr_deriv ?_
  rw [hn', hℓ']; field_simp; ring

/-- Bound `|(ψ₀ a + C b)/ℓ| ≤ 2ψ₀ B_ξ ε_D (1 + 2B_ξ)` on the error in the slope equation. -/
private theorem base_reduced_ring_s_lit3_4_aux_crow_bound (ψ₀ a b C ℓ Bξ εD : ℝ) (hψ₀ : 0 ≤ ψ₀)
    (hBξ : 1 ≤ Bξ) (hεD : 0 ≤ εD)
    (ha : |a| ≤ Bξ * εD) (hb : |b| ≤ Bξ * εD) (hC : |C| ≤ 2 * ψ₀ * Bξ) (hℓ : 1 / 2 ≤ ℓ) :
    |(ψ₀ * a + C * b) / ℓ| ≤ 2 * ψ₀ * Bξ * εD * (1 + 2 * Bξ) := by
  have hℓ0 : 0 < ℓ := by linarith
  rw [abs_div, abs_of_pos hℓ0, div_le_iff₀ hℓ0]
  have h1 : |ψ₀ * a + C * b| ≤ ψ₀ * (Bξ * εD) + (2 * ψ₀ * Bξ) * (Bξ * εD) := by
    calc |ψ₀ * a + C * b| ≤ |ψ₀ * a| + |C * b| := abs_add_le _ _
      _ = ψ₀ * |a| + |C| * |b| := by rw [abs_mul, abs_mul, abs_of_nonneg hψ₀]
      _ ≤ ψ₀ * (Bξ * εD) + (2 * ψ₀ * Bξ) * (Bξ * εD) := by
          gcongr
  refine h1.trans ?_
  have h0 : 0 ≤ ψ₀ * Bξ * εD * (1 + 2 * Bξ) := by positivity
  nlinarith

/-- The coordinates of `R̃(t, t_in) e₀` solve the recipe pair with coefficients `σ a_c` and `σ
b_c`. -/
private theorem base_reduced_ring_s_lit3_4_aux_rtil {κ : ℝ} {M : ℕ} {g : RingGeom}
    {B : Layer.NodeBackground g} (R : Layer.NodeRecipeKin κ M B)
    (hμ : ContinuousOn B.mu (Icc B.tIn B.τ)) (hτ : B.tIn ≤ B.τ) (u : ℝ) (hu : u ∈ Icc B.tIn B.τ) :
    HasDerivWithinAt (fun t ↦ (R.Rtil t B.tIn (e 0)) 0)
      (B.sigma κ * (R.ac u * (R.Rtil u B.tIn (e 0)) 1)) (Icc B.tIn B.τ) u ∧
    HasDerivWithinAt (fun t ↦ (R.Rtil t B.tIn (e 0)) 1)
      (B.sigma κ * (R.bc u * (R.Rtil u B.tIn (e 0)) 0)) (Icc B.tIn B.τ) u := by
  have hP := Layer.Rtil_prop R hμ
  have h0 : B.tIn ∈ Icc B.tIn B.τ := ⟨le_rfl, hτ⟩
  have heq := hP.eqn B.tIn h0 u hu
  have h1 := ((ContinuousLinearMap.apply ℝ R2 (e 0)).hasFDerivAt.comp_hasDerivWithinAt u heq)
  have hc : ∀ i : Fin 2, HasDerivWithinAt (fun t ↦ (R.Rtil t B.tIn (e 0)) i)
      (((B.sigma κ • Layer.ampGen (R.ac u) (R.bc u)) (R.Rtil u B.tIn (e 0))) i)
        (Icc B.tIn B.τ) u := fun i ↦
    ((EuclideanSpace.proj i : R2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt u h1)
  have hab := Layer.ampGen_opNorm_apply_aux (R.ac u) (R.bc u) (R.Rtil u B.tIn (e 0))
  constructor
  · refine (hc 0).congr_deriv ?_
    rw [show (B.sigma κ • Layer.ampGen (R.ac u) (R.bc u)) (R.Rtil u B.tIn (e 0)) =
        B.sigma κ • (Layer.ampGen (R.ac u) (R.bc u) (R.Rtil u B.tIn (e 0))) from rfl,
      PiLp.smul_apply, smul_eq_mul, hab.1]
  · refine (hc 1).congr_deriv ?_
    rw [show (B.sigma κ • Layer.ampGen (R.ac u) (R.bc u)) (R.Rtil u B.tIn (e 0)) =
        B.sigma κ • (Layer.ampGen (R.ac u) (R.bc u) (R.Rtil u B.tIn (e 0))) from rfl,
      PiLp.smul_apply, smul_eq_mul, hab.2]

/-- The velocity gradient of a well-formed node background is `C¹` in time. -/
private theorem base_reduced_ring_s_cyl_7_aux_D_C1 {g : RingGeom}
    (B : Layer.NodeBackground g) (hwf : B.WellFormed) :
    ContDiffOn ℝ 1 (fun t ↦ B.D t) (Icc B.tIn B.τ) := by
  have h := (EulerBlowup.Kit.fderiv_slice_contDiffOn_open B.U B.tIn B.τ hwf.tIn_lt _
    (Layer.NodeBackground.WellFormed.isOpen_slab34 g)
      (Layer.NodeBackground.WellFormed.smoothU_slab hwf)).2
  have hmaps : MapsTo (fun t : ℝ ↦ (t, (0 : R2))) (Icc B.tIn B.τ)
      (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) :=
        fun t ht ↦ ⟨ht, Layer.NodeBackground.WellFormed.zero_mem_slab34 g⟩
  exact (h.comp (contDiffOn_id.prodMk contDiffOn_const) hmaps).of_le (by exact_mod_cast le_top)

/-- The swirl gradient of a well-formed node background is `C¹` in time. -/
private theorem base_reduced_ring_s_cyl_7_aux_G_C1 {g : RingGeom}
    (B : Layer.NodeBackground g) (hwf : B.WellFormed) :
    ContDiffOn ℝ 1 (fun t ↦ B.G t) (Icc B.tIn B.τ) := by
  have h := (EulerBlowup.Kit.fderiv_slice_contDiffOn_open B.Th B.tIn B.τ hwf.tIn_lt _
    (Layer.NodeBackground.WellFormed.isOpen_slab34 g)
      (Layer.NodeBackground.WellFormed.smoothTh_slab hwf)).2
  have hmaps : MapsTo (fun t : ℝ ↦ (t, (0 : R2))) (Icc B.tIn B.τ)
      (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) :=
        fun t ht ↦ ⟨ht, Layer.NodeBackground.WellFormed.zero_mem_slab34 g⟩
  have hF : ContDiffOn ℝ ∞ (fun t ↦ fderiv ℝ (B.Th t) (0 : R2)) (Icc B.tIn B.τ) :=
    h.comp (contDiffOn_id.prodMk contDiffOn_const) hmaps
  have hi : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun t ↦ pd i (B.Th t) 0) (Icc B.tIn B.τ) := fun i ↦
    (hF.clm_apply contDiffOn_const).congr (fun t _ ↦ rfl)
  have hG : ContDiffOn ℝ ∞ (fun t ↦ B.G t) (Icc B.tIn B.τ) :=
    (((hi 0).smul contDiffOn_const).add ((hi 1).smul contDiffOn_const)).congr (fun t _ ↦ rfl)
  exact hG.of_le (by exact_mod_cast le_top)

/-- On a well-formed node background the normalised wave vector of a recipe is `C¹`. -/
private theorem base_reduced_ring_s_cyl_7_aux_xiN_C1 {g : RingGeom}
    (B : Layer.NodeBackground g) (hwf : B.WellFormed)
    {κ : ℝ} {M : ℕ}
    (hM : 1 ≤ M) (R : Layer.NodeRecipeKin κ M B) : ContDiffOn ℝ 1 R.xiN (Icc B.tIn B.τ) := by
  have hd := Layer.hasDerivWithinAt_xiN B hwf M hM R.Xt R.phase
  have hcont : ContinuousOn (fun s ↦ Layer.xiN R.Xt s) (Icc B.tIn B.τ) :=
    fun t ht ↦ (hd t ht).continuousWithinAt
  have hD := Layer.NodeBackground.WellFormed.continuousOn_D hwf
  have hadj : Continuous (fun L : R2 →L[ℝ] R2 ↦ ContinuousLinearMap.adjoint L) :=
    (ContinuousLinearMap.adjoint : (R2 →L[ℝ] R2) ≃ₗᵢ⋆[ℝ] (R2 →L[ℝ] R2)).continuous
  have hder : ContinuousOn (fun t ↦ -(ContinuousLinearMap.adjoint (B.D t) (Layer.xiN R.Xt t)))
      (Icc B.tIn B.τ) :=
    ((hadj.comp_continuousOn hD).clm_apply hcont).neg
  exact Tower.reduced_dressed_prefix_aux_smooth_C1 hwf.tIn_lt hd hder

/-- With continuous `μ`, the accumulated stretching `∫μ` is `C¹`. -/
private theorem base_reduced_ring_s_cyl_7_aux_imu_C1 {g : RingGeom} (B : Layer.NodeBackground g)
    (hμ : ContinuousOn B.mu (Icc B.tIn B.τ)) (hτ : B.tIn < B.τ) :
      ContDiffOn ℝ 1 B.imu (Icc B.tIn B.τ) :=
  Tower.reduced_dressed_prefix_aux_smooth_C1 hτ (fun t _ ↦ Layer.Rtil_prop_aux_imu B hμ t) hμ

/-- With node 1 at the origin at time 0 the node background of layer 1 has `A_flat = A₀`. -/
theorem base_reduced_ring_s_lit3_4_aux_habAflat {g : RingGeom} {Pr : Profiles} (Cg : ℝ → ℝ)
    (b : RingBaseParams g) (p : Tower.BaseParams)
    (T : TowerData g b.kapC Pr) (hB : T.BaseOKRing Cg b) (hbase' : T.pl.base = p)
    (hnode1 : T.node 1 0 = 0) (τ' : ℝ) (ht1 : 0 ≤ τ') (htIn : T.pl.tIn 1 = 0) :
    (T.nbg 1 (τ')).Aflat = T.pl.base.A0 := by
  have hrel : T.nodeRel 1 0 = 0 := by unfold TowerData.nodeRel; rw [hnode1, hB.xc_zero, sub_zero]
  have hTh : (T.nbg 1 (τ')).Th (T.nbg 1 (τ')).tIn = fun x ↦ b.GamBar x + b.Gam0 p Pr.f x := by
    funext x
    change T.GamFlat 1 (min (T.pl.tIn 1) (τ'))
        (T.nodeRel 1 (max (min (T.pl.tIn 1) (τ')) (T.pl.tIn 1)) + x) = _
    rw [htIn, min_eq_left ht1, max_self, hrel, zero_add]
    unfold TowerData.GamFlat TowerData.GamBarS
    rw [Finset.sum_range_one, hB.xc_zero, zero_add, hB.GamBar_eq, hB.gam0_init, hbase']
  have hρ0 : 0 < min (g.R₀ / 2) (b.ell0 / 2) :=
    lt_min (by linarith [g.R₀_pos]) (by linarith [b.ell0_pos])
  have hloc : ∀ x ∈ Metric.ball (0 : R2) (min (g.R₀ / 2) (b.ell0 / 2)),
      b.GamBar x + b.Gam0 p Pr.f x = b.Gbar0 + p.Theta0 * Real.sin (p.N0 * x 1) := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have h1 : b.η ‖x‖ = 1 := b.η_one _ (by linarith [min_le_left (g.R₀ / 2) (b.ell0 / 2)])
    have h2 : Pr.f (b.ell0⁻¹ • x) = 1 := Pr.hf.eq_one _ (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 b.ell0_pos.le), inv_mul_le_iff₀ b.ell0_pos]
      linarith [min_le_right (g.R₀ / 2) (b.ell0 / 2)])
    unfold RingBaseParams.GamBar RingBaseParams.Gam0
    rw [h1, h2]; ring
  have hev : (fun x ↦ b.GamBar x + b.Gam0 p Pr.f x) =ᶠ[𝓝 (0 : R2)]
      fun x ↦ b.Gbar0 + p.Theta0 * Real.sin (p.N0 * x 1) :=
    Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds 0 hρ0) hloc
  have hproj : HasFDerivAt (fun x : R2 ↦ x 1) (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) 0 :=
    (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).hasFDerivAt
  have hmodel : HasFDerivAt (fun x : R2 ↦ b.Gbar0 + p.Theta0 * Real.sin (p.N0 * x 1))
      ((p.Theta0 * p.N0) • (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ)) 0 := by
    have h1 := (((hproj.const_mul p.N0).sin).const_mul p.Theta0).const_add b.Gbar0
    refine h1.congr_fderiv ?_
    have h0 : p.N0 * (0 : R2) 1 = 0 := by simp
    rw [h0, Real.cos_zero, one_smul, smul_smul]
  have hfd : fderiv ℝ ((T.nbg 1 (τ')).Th (T.nbg 1 (τ')).tIn) 0 =
      (p.Theta0 * p.N0) • (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) := by
    rw [hTh, hev.fderiv_eq]; exact hmodel.fderiv
  have hΘ : p.Theta0 * p.N0 = -p.A0 := by
    unfold Tower.BaseParams.Theta0; field_simp [p.N0_pos.ne']
  unfold Layer.Background.Aflat Layer.Background.G pd
  rw [hfd, hbase']
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hΘ]
  have he0 : (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) (e 0) = 0 := by simp [e]
  have he1 : (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) (e 1) = 1 := by simp [e]
  rw [he0, he1, mul_zero, zero_smul, zero_add, mul_one, norm_smul, norm_neg,
    Real.norm_of_nonneg (zero_le_one.trans p.A0_ge)]
  have : ‖(e 1 : R2)‖ = 1 := by simp [e]
  rw [this, mul_one]

/-- Reads of the recipe of layer 1 on the base stage: `a_c` and `b_c` in terms of the swirl gradient
factor, the level, the buoyancy ratio, `e^(±∫μ)`, the slope and the angle, and the growth and drive
are those of the tower. -/
theorem base_reduced_ring_s_lit3_4_aux_habreads {g : RingGeom} {Pr : Profiles}
    (b : RingBaseParams g) (T : TowerData g b.kapC Pr)
    (t₁ : ℝ) (htIn : T.pl.tIn 1 = 0) (hAflat : (T.nbg 1 t₁).Aflat = T.pl.base.A0)
    (R : Layer.NodeRecipeKin b.kapC (T.pl.P 1).M (T.nbg 1 t₁)) (hK : T.IsKinOnRing 1 t₁ R)
    (u : ℝ) (hu : u ∈ Icc 0 t₁) (cG : ℝ)
    (hG : (T.nbg 1 t₁).G u = (cG * (T.pl.base.Theta0 * T.pl.base.N0)) • T.pl.xiN 0 u)
    (hL : inner ℝ (perp (T.pl.xiN 1 u)) (T.pl.xiN 0 u) ≠ 0) (hψ₀ : T.pl.psi0 1 ≠ 0)
    (hκ : 0 < b.kapC) :
    R.ac u = cG / inner ℝ (perp (T.pl.xiN 1 u)) (T.pl.xiN 0 u) * Real.exp ((T.nbg 1 t₁).imu u) *
        (T.pl.psi0 1 ^ 2 / feedDen (T.pl.psi0 1) (T.pl.childC 0 u)) ∧
    R.bc u = inner ℝ (perp (T.pl.xiN 1 u)) (T.pl.xiN 0 u) * ((T.nbg 1 t₁).kappaC u / b.kapC) *
      Real.exp (-(T.nbg 1 t₁).imu u) *
        (Real.cos (T.pl.ψ u) - T.pl.childC 0 u / T.pl.psi0 1 * Real.sin (T.pl.ψ u)) ∧
    R.growth u = T.pl.growth 1 u ∧ R.whatDc u = T.pl.whatD 1 u := by
  have hκ0 : b.kapC ≠ 0 := hκ.ne'
  have huI : u ∈ Icc (T.pl.tIn 1) t₁ := by rw [htIn]; exact hu
  have hx0 : T.pl.xiN 0 u = frameE2 (T.pl.ψ u) := by simp [Tower.TowerData.xiN]
  have hn0 : ‖T.pl.xiN 0 u‖ = 1 := by
    rw [hx0]; exact BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
  set L : ℝ := inner ℝ (perp (T.pl.xiN 1 u)) (T.pl.xiN 0 u) with hLdef
  have hCform : T.pl.childC 0 u =
      T.pl.psi0 1 * inner ℝ (T.pl.xiN 1 u) (frameE2 (T.pl.ψ u)) / L := by
    unfold Tower.TowerData.childC; rw [hn0, inv_one, one_smul, hLdef, hx0, mul_div_assoc]
  obtain ⟨hξ0, -, hsq, -⟩ :=
    base_reduced_ring_s_lit3_4_aux_coords (T.pl.xiN 1 u) (T.pl.ψ u) (T.pl.psi0 1)
        (T.pl.childC 0 u) L hψ₀ hL
    (by rw [hLdef, hx0]) hCform
  have hxiN : Layer.xiN R.Xt u = T.pl.xiN 1 u := (hK.xiN_eq u huI).symm
  obtain ⟨ha, hb⟩ := hK.exact u huI
  have hΘ : T.pl.base.Theta0 * T.pl.base.N0 = -T.pl.base.A0 := by
    unfold Tower.BaseParams.Theta0; field_simp [T.pl.base.N0_pos.ne']
  have hA0 : T.pl.base.A0 ≠ 0 := (lt_of_lt_of_le one_pos T.pl.base.A0_ge).ne'
  obtain ⟨hgr, hwh⟩ := K0h_growth_eq T 1 t₁ R hK u huI
  refine ⟨?_, ?_, hgr.symm, hwh.symm⟩
  · change R.ad u * Real.exp ((T.nbg 1 t₁).imu u) = _
    have ha' : R.ad u = Layer.aCoef (T.nbg 1 t₁).toBackground R.Xt u := ha
    rw [ha', Layer.aCoef, hxiN, hsq]
    have hGeq : Layer.Background.G (T.nbg 1 t₁).toBackground u =
        (cG * (T.pl.base.Theta0 * T.pl.base.N0)) • T.pl.xiN 0 u := hG
    have hAeq : Layer.Background.Aflat (T.nbg 1 t₁).toBackground = T.pl.base.A0 := hAflat
    rw [hGeq, hAeq, inner_smul_right, ← hLdef, hΘ]
    unfold feedDen
    field_simp
  · change R.bd u * Real.exp (-(T.nbg 1 t₁).imu u) = _
    have hb' : b.kapC * R.bd u = (T.nbg 1 t₁).kappaC u * Layer.bCoef R.Xt u := hb
    rw [Layer.bCoef, hxiN, hξ0] at hb'
    have hbd : R.bd u = (T.nbg 1 t₁).kappaC u *
        (L * (Real.cos (T.pl.ψ u) - T.pl.childC 0 u / T.pl.psi0 1 * Real.sin (T.pl.ψ u))) /
        b.kapC := by
      grind
    rw [hbd]
    field_simp

/-- Before the manoeuvre the base run is frozen: zero angle and base shear, `ξ₀ = e₁`, `ξ₁ = e₀`. -/
private theorem base_reduced_ring_s_lit3_4_aux_frozen {g : RingGeom} {Pr : Profiles} (Cg : ℝ → ℝ)
    (b : RingBaseParams g)
    (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T₀ T' : TowerData g b.kapC Pr) (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ)
    (hrun : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T' 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁)
    (hB' : T'.BaseOKRing Cg b) (hreg : T'.RunRegular 0 t₁) (hms : T'.pl.manStart 1 ≤ t₁) :
    ∀ u ∈ Icc 0 (T'.pl.manStart 1), T'.pl.ψ u = 0 ∧ T'.pl.Om0 u = 0 ∧ T'.pl.xiN 0 u = e 1 ∧
    T'.pl.xiN 1 u = e 0 := by
  obtain ⟨hA, -, -, hkt₁, hkms, -, -, -, -, -, -, -, hsmooth, -, -,
      -, hsteer, hreal, -, -⟩ := id hrun
  have ht0' : T'.pl.t 0 = T₀.pl.t 0 := (hA.pl.times 0 le_rfl).1
  have ha : T₀.pl.t 0 = 0 := by rw [← ht0']; exact hB'.t_zero
  rw [ha] at hkt₁ hkms
  have h01 : 0 < t₁ := hkms.trans_le hms
  have htIn : T'.pl.tIn 1 = 0 := by change T'.pl.t 0 = 0; exact hB'.t_zero
  set ms := T'.pl.manStart 1
  obtain ⟨hwin0, -⟩ := base_drive_window_ring Cg b K hK χ₀ hχ η T₀ T' c (1 / 80) t₁ hrun hB'
  rw [ha, min_eq_right hms] at hwin0
  have hOm : ∀ u ∈ Icc 0 ms, T'.pl.Om0 u = 0 := by
    intro u hu
    unfold Tower.TowerData.Om0
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun τ hτ ↦ by
      have hτ' : τ ∈ Icc (0 : ℝ) ms := by
        rw [uIcc_of_le hu.1] at hτ; exact ⟨hτ.1, hτ.2.trans hu.2⟩
      change Real.sin (T'.pl.ψ τ) = 0
      rw [(hwin0 τ hτ').1, Real.sin_zero])]
    simp
  have hsr : T'.SteerAlongRun η t₁ := hsteer
  have hV0 : ∀ s ∈ Icc 0 ms, ∀ x, T'.Vlt 1 s x = 0 := by
    intro s hs x
    have hst : s ∈ Icc 0 t₁ := ⟨hs.1, hs.2.trans hms⟩
    obtain ⟨hvst, -, -⟩ := hsr.2 s hst
    have hPsi : ReducedSystem.PsiSt g η T'.xc T'.pl.ψ s = fun _ ↦ 0 := by
      funext y; simp [ReducedSystem.PsiSt, (hwin0 s hs).2]
    have hvs : ∀ y, T'.vSt s y = 0 := by
      intro y; rw [hvst, ReducedSystem.vSt, hPsi]; simp [vOfPsi, Ring3D.streamVel, perpGrad, pd]
    have hl0 : ∀ y, T'.pl.uL 0 s (y - T'.xc s) =
        vOfPsi g (fun y ↦ T'.pl.Om0 s / T'.pl.base.N0 ^ 2 * g.r₀ *
        Real.cos (T'.pl.base.N0 * (inner ℝ (T'.pl.xiN 0 s) (y - T'.xc s) + T'.basePhaseOff s)) *
          Pr.f (b.ell0⁻¹ • y)) y :=
      (hB'.layer0 s hs.1).2.1
    have hu0 : ∀ z, T'.pl.uL 0 s z = 0 := by
      intro z
      have h := hl0 (z + T'.xc s)
      rw [add_sub_cancel_right] at h
      rw [h, hOm s hs]
      simp [vOfPsi, Ring3D.streamVel, perpGrad, pd]
    simp only [Tower.TowerData.Vlt, Tower.TowerData.vStS, Finset.sum_range_one, hvs, hu0, add_zero]
  have hD0 : ∀ s ∈ Icc 0 ms, (T'.nbg 1 s).D s = 0 := by
    intro s hs
    have hU : ∀ x, (T'.nbg 1 s).U s x = (T'.nbg 1 s).U s 0 := by
      intro x; dsimp only [Tower.TowerData.nbg]; rw [min_self, hV0 s hs, hV0 s hs]
    have hc : (T'.nbg 1 s).U s = fun _ ↦ (T'.nbg 1 s).U s 0 := funext hU
    change fderiv ℝ ((T'.nbg 1 s).U s) 0 = 0
    rw [hc]; exact fderiv_const_apply _
  obtain ⟨R, hKin, -⟩ := hreal 1 le_rfl le_rfl
  have hwf : (T'.nbg 1 t₁).WellFormed :=
    (nbg_regular_along_run g b.kapC Pr K hK χ₀ hχ η b T₀ T' 0 c (1 / 80) _ _ t₁ hrun hreg
    1 le_rfl le_rfl (by rw [htIn]; exact h01)).1
  have htr := (K1_xiN_transport_ring T' 1 t₁ R hKin hwf).1
  rw [htIn] at htr
  have hder : ∀ s ∈ Icc 0 ms, HasDerivWithinAt (T'.pl.xiN 1) 0 (Icc 0 t₁) s := by
    intro s hs
    have h := htr s ⟨hs.1, hs.2.trans hms⟩
    simp only [hD0 s hs, map_zero, zero_apply, neg_zero] at h
    exact h
  have hcont : ContinuousOn (T'.pl.xiN 1) (Icc 0 ms) := fun s hs ↦
    ((hder s hs).continuousWithinAt).mono (Icc_subset_Icc le_rfl hms)
  have hconst : ∀ s ∈ Icc 0 ms, T'.pl.xiN 1 s = T'.pl.xiN 1 0 := by
    intro s hs
    refine constant_of_has_deriv_right_zero hcont (fun x hx ↦ ?_) s hs
    exact (hder x ⟨hx.1, hx.2.le⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE (hx.2.trans_le hms)) (Icc_subset_Icc hx.1 le_rfl))
  have hseed : T'.pl.xiN 1 0 = e 0 := by
    have hM : 1 ≤ (T'.pl.P 1).M := by
      unfold Layer.LayerParams.M; exact Nat.one_le_ceil_iff.2
          (by have := (T'.pl.P 1).β_pos; positivity)
    have h1 : T'.pl.xiN 1 0 = Layer.xiN R.Xt 0 :=
      hKin.xiN_eq 0 (by rw [htIn]; exact ⟨le_rfl, h01.le⟩)
    have h2 := Layer.xiN_tIn_eq_seedDir (T'.nbg 1 t₁) (T'.pl.P 1).M hM R.Xt R.phase
    have h3 : (T'.nbg 1 t₁).tIn = 0 := htIn
    rw [h3] at h2
    rw [h1, h2]
    simp [Layer.Background.seedDir, Layer.Background.e1', Layer.Background.e2', Tower.TowerData.nbg,
        Tower.TowerData.frameAt,
      Tower.TowerData.entryXOf, frameE1]
  intro u hu
  refine ⟨(hwin0 u hu).1, hOm u hu, ?_, by rw [hconst u hu, hseed]⟩
  have hx : T'.pl.xiN 0 u = frameE2 (T'.pl.ψ u) := by simp [Tower.TowerData.xiN]
  rw [hx, (hwin0 u hu).1]; simp [frameE2]

/-- A `C¹` function bounded by `A X` on `[a, b]` has a `C¹` extension bounded by `(A + 1) X`. -/
private theorem base_reduced_ring_s_lit3_4_aux_ext2 (f : ℝ → ℝ) (a b A X : ℝ)
    (hab : a < b) (hX : 0 ≤ X)
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (hA : ∀ x ∈ Icc a b, |f x| ≤ A * X) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 1 g ∧ (∀ x ∈ Icc a b, g x = f x) ∧ ∀ x, |g x| ≤ (A + 1) * X := by
  rcases hX.eq_or_lt with hX0 | hXpos
  · refine ⟨fun _ ↦ 0, contDiff_const, fun x hx ↦ ?_, fun x ↦ by rw [← hX0]; simp⟩
    have h := hA x hx
    rw [← hX0, mul_zero, abs_nonpos_iff] at h
    exact h.symm
  · set f' : ℝ → ℝ := derivWithin f (Icc a b)
    have hd : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x := fun x hx ↦
      ((hf.differentiableOn one_ne_zero) x hx).hasDerivWithinAt
    have hc : ContinuousOn f' (Icc a b) := hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
    set Df : ℝ := |f' a| + |f' b|
    obtain ⟨g, hg, hgf, hgb⟩ :=
      base_reduced_ring_s_lit3_4_aux_ext f f' a b (A * X) (X / (Df + 1)) hab
          (by positivity) hd hc hA
    refine ⟨g, hg, hgf, fun x ↦ (hgb x).trans ?_⟩
    have h1 : X / (Df + 1) * Df ≤ X := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    linarith

/-- `|x e^z/y - 1| ≤ 3(a + b + c)` for `x`, `y` within `a`, `b` of 1, `|z| ≤ c`, `a + b + c ≤
1/4`. -/
private theorem base_reduced_ring_s_lit3_4_aux_dress2 (x y z a b c : ℝ) (hx : |x - 1| ≤ a)
    (hy : |y - 1| ≤ b) (hz : |z| ≤ c)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a + b + c ≤ 1 / 4) :
    |x / y * Real.exp z - 1| ≤ 3 * (a + b + c) := by
  have hy0 : 3 / 4 ≤ y := by have := (abs_le.1 hy).1; linarith
  have hypos : 0 < y := by linarith
  have hez : |Real.exp z - 1| ≤ 2 * |z| :=
    Real.abs_exp_sub_one_le (by have := abs_nonneg z; linarith)
  have hez' : Real.exp z ≤ 1 + 2 * c := by
    have := (abs_le.1 hez).2; linarith [(abs_le.1 hz).2, abs_nonneg z]
  have hepos : 0 < Real.exp z := Real.exp_pos z
  have hnum : |x * Real.exp z - y| ≤ a * (1 + 2 * c) + 2 * c + b := by
    have hsplit : x * Real.exp z - y = (x - 1) * Real.exp z + (Real.exp z - 1) + (1 - y) := by ring
    rw [hsplit]
    have h1 : |(x - 1) * Real.exp z| ≤ a * (1 + 2 * c) := by
      rw [abs_mul, abs_of_pos hepos]; exact mul_le_mul hx hez' hepos.le ha
    have h3 : |1 - y| ≤ b := by rw [abs_sub_comm]; exact hy
    calc |(x - 1) * Real.exp z + (Real.exp z - 1) + (1 - y)|
        ≤ |(x - 1) * Real.exp z + (Real.exp z - 1)| + |1 - y| := abs_add_le _ _
      _ ≤ |(x - 1) * Real.exp z| + |Real.exp z - 1| + |1 - y| := by
        linarith [abs_add_le ((x - 1) * Real.exp z) (Real.exp z - 1)]
      _ ≤ _ := by linarith
  have heq : x / y * Real.exp z - 1 = (x * Real.exp z - y) / y := by field_simp
  rw [heq, abs_div, abs_of_pos hypos, div_le_iff₀ hypos]
  nlinarith [mul_nonneg ha hc, mul_nonneg hb (by linarith : 0 ≤ a + b + c)]

/-- `|x y e^(-z) - 1| ≤ 3(a + b + c)` under the same conditions. -/
private theorem base_reduced_ring_s_lit3_4_aux_dress3 (x y z a b c : ℝ) (hx : |x - 1| ≤ a)
    (hy : |y - 1| ≤ b) (hz : |z| ≤ c)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a + b + c ≤ 1 / 4) :
    |y * x * Real.exp (-z) - 1| ≤ 3 * (a + b + c) := by
  have hez : |Real.exp (-z) - 1| ≤ 2 * |-z| :=
    Real.abs_exp_sub_one_le (by rw [abs_neg]; have := abs_nonneg z; linarith)
  rw [abs_neg] at hez
  have hez' : Real.exp (-z) ≤ 1 + 2 * c := by
    have := (abs_le.1 hez).2; linarith [(abs_le.1 hz).2, abs_nonneg z]
  have hepos : 0 < Real.exp (-z) := Real.exp_pos _
  have hxle : |x| ≤ 1 + a := by grind
  have hsplit : y * x * Real.exp (-z) - 1 = (y - 1) * (x * Real.exp (-z)) +
      (x - 1) * Real.exp (-z) + (Real.exp (-z) - 1) := by ring
  rw [hsplit]
  have h1 : |(y - 1) * (x * Real.exp (-z))| ≤ b * ((1 + a) * (1 + 2 * c)) := by
    rw [abs_mul, abs_mul, abs_of_pos hepos]
    exact mul_le_mul hy (mul_le_mul hxle hez' hepos.le (by linarith)) (by positivity) hb
  have h2 : |(x - 1) * Real.exp (-z)| ≤ a * (1 + 2 * c) := by
    rw [abs_mul, abs_of_pos hepos]; exact mul_le_mul hx hez' hepos.le ha
  calc |(y - 1) * (x * Real.exp (-z)) + (x - 1) * Real.exp (-z) + (Real.exp (-z) - 1)|
      ≤ |(y - 1) * (x * Real.exp (-z)) + (x - 1) * Real.exp (-z)| + |Real.exp (-z) - 1| :=
        abs_add_le _ _
    _ ≤ |(y - 1) * (x * Real.exp (-z))| + |(x - 1) * Real.exp (-z)| + |Real.exp (-z) - 1| := by
        grind
    _ ≤ b * ((1 + a) * (1 + 2 * c)) + a * (1 + 2 * c) + 2 * c := by linarith
    _ ≤ 3 * (a + b + c) := by
      nlinarith [mul_nonneg ha hc, mul_nonneg hb ha, mul_nonneg hb hc,
          mul_nonneg (mul_nonneg hb ha) hc]

set_option maxHeartbeats 800000 in
-- 253031 heartbeats: 30 `simp`, 23 `linarith`, 6 `field_simp`; 563-line proof, 33-line statement
/-- The reduced equation of the base stage: when the stretching rate, buoyancy error, level error
and velocity gradient error satisfy `4(μ̄ t₁ + κ̄) + 4ε_L + 4κ_δ ≤ ε_R ≤ 1` and
`24 μ̄ t₁ + 8 B_ξ(1 + 2B_ξ) ε_D/√(κ A₀) ≤ η_R`, there is a `C¹` dressing in `InAdditiveBox ε_R η_R`
that the reduced run solves from the planar base state. -/
theorem base_reduced_ring {g : RingGeom} {Pr : Profiles} (Cg : ℝ → ℝ) (b : RingBaseParams g)
    (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T₀ T' : TowerData g b.kapC Pr) (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ)
    (hrun : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T' 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁) (hB' : T'.BaseOKRing Cg b)
    (hms : T₀.pl.manStart 1 ≤ t₁) (hag : Evolution.RunsAgreeUpTo T₀ T' 0 (T₀.pl.manStart 1))
    (hreg : T'.RunRegular 0 t₁)
    (εD Bξ εL : ℝ) (hεD : 0 ≤ εD) (hBξ : 1 ≤ Bξ) (hεL : 0 ≤ εL) (hεL2 : εL ≤ 1 / 2)
    (hE : ∀ s ∈ Icc 0 t₁,
      ‖(T'.nbg 1 t₁).D s - ((deriv T'.pl.ψ s) • Evolution.Jop +
        (T'.pl.Om0 s) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T'.pl.ψ s)))
          (perp (frameE2 (T'.pl.ψ s))))‖ ≤ εD)
    (hξ : ∀ s ∈ Icc 0 t₁, ‖T'.pl.xiN 1 s‖ ≤ Bξ)
    (hlev : ∀ s ∈ Icc 0 t₁, |inner ℝ (perp (T'.pl.xiN 1 s)) (T'.pl.xiN 0 s) - 1| ≤ εL)
    (κδ : ℝ) (hκδ : 0 ≤ κδ)
    (hGnode : ∀ s ∈ Icc 0 t₁, ∃ cG : ℝ, |cG - 1| ≤ κδ ∧ (T'.nbg 1 t₁).G s =
      (cG * (T'.pl.base.Theta0 * T'.pl.base.N0)) • T'.pl.xiN 0 s)
    (μbar κbar εR ηR : ℝ) (hμ : ∀ t' ∈ Icc 0 t₁, |(T'.nbg 1 t₁).mu t'| ≤ μbar ∧
      |(T'.nbg 1 t₁).imu t'| ≤ μbar * t₁)
    (hκr : ∀ t' ∈ Icc 0 t₁, |(T'.nbg 1 t₁).kappaC t' / b.kapC - 1| ≤ κbar)
    (hκC1 : ContDiffOn ℝ 1 (fun s ↦ (T'.nbg 1 t₁).kappaC s) (Icc 0 t₁))
    (hεR : 4 * (μbar * t₁ + κbar) + 4 * εL + 4 * κδ ≤ εR) (hεR1 : εR ≤ 1)
    (hηR : 4 * μbar * t₁ * 6 + 8 * Bξ * (1 + 2 * Bξ) * εD /
      Real.sqrt (b.kapC * T'.pl.base.A0) ≤ ηR) :
    ∃ dR : ReducedSystem.Dressing, dR.IsC1 ∧ dR.InAdditiveBox εR ηR ∧
      ReducedSystem.SolvesDressedRs (T'.pl.psi0 1) dR (fun s ↦
          T'.pl.ψ (T'.pl.ofSlow 0 s) / T'.pl.psi0 1)
        (T'.pl.zOf 0) 0
        (T'.pl.slow 0 t₁) ∧
      T'.pl.zOf 0 0 = rsInit (T'.pl.psi0 1) 0 (T'.pl.growth 1 (T'.pl.manStart 1))
        (Real.tanh (Real.sqrt (b.kapC * T'.pl.base.A0) * T'.pl.manStart 1) *
          T'.pl.growth 1 (T'.pl.manStart 1)) := by
  obtain ⟨hA, -, -, hkt₁, hkms, -, -, -, -, -, -, -, hsmooth, ⟨hdiff0, hdifft₁, -⟩, -, -,
      hsteer, hreal, hNK, -⟩ := id hrun
  have hagpl := hag.1
  have hmsEq : T₀.pl.manStart 1 = T'.pl.manStart 1 := hagpl.2.2.2 (Or.inl le_rfl)
  have ht0' : T'.pl.t 0 = T₀.pl.t 0 := (hA.pl.times 0 le_rfl).1
  have ha : T₀.pl.t 0 = 0 := by rw [← ht0']; exact hB'.t_zero
  rw [ha] at hkt₁ hkms hdiff0
  rw [hmsEq] at hms
  set ms := T'.pl.manStart 1 with hmsdef
  have hms0 : 0 ≤ ms := hkms.le
  have h01 : 0 < t₁ := hkms.trans_le hms
  have htIn : T'.pl.tIn 1 = 0 := by change T'.pl.t 0 = 0; exact hB'.t_zero
  have hnorm : b.kapC * T'.pl.base.A0 = 1e5 := hB'.normalisation
  have hA0 : 1 ≤ T'.pl.base.A0 := T'.pl.base.A0_ge
  have hN0 : 0 < T'.pl.base.N0 := T'.pl.base.N0_pos
  have hκ : 0 < b.kapC := by
    by_contra h; push Not at h
    have : b.kapC * T'.pl.base.A0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by linarith)
    linarith
  set σ₀ : ℝ := Real.sqrt (b.kapC * T'.pl.base.A0)
  have hσ₀pos : 0 < σ₀ := Real.sqrt_pos.2 (by rw [hnorm]; norm_num)
  have hσ₀sq : σ₀ ^ 2 = b.kapC * T'.pl.base.A0 := Real.sq_sqrt (by rw [hnorm]; norm_num)
  set ψ₀ : ℝ := T'.pl.psi0 1 with hψ₀def
  have hψ₀pos : 0 < ψ₀ := by
    rw [hψ₀def]; unfold Tower.TowerData.psi0 Layer.LayerParams.psi0
    rw [hB'.steer1, hB'.units1]
    exact mul_pos (by positivity) (Real.rpow_pos_of_pos (by rw [hnorm]; norm_num) _)
  have hΘN : T'.pl.base.Theta0 * T'.pl.base.N0 = -T'.pl.base.A0 := by
    unfold Tower.BaseParams.Theta0; field_simp
  have hx0 : ∀ t, T'.pl.xiN 0 t = frameE2 (T'.pl.ψ t) := fun t ↦ by simp [Tower.TowerData.xiN]
  have hfn : ∀ u, ‖frameE2 (T'.pl.ψ u)‖ = 1 :=
    fun u ↦ BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
  have hn0 : ∀ t, ‖T'.pl.xiN 0 t‖ = 1 := fun t ↦ by rw [hx0]; exact hfn t
  have hAg : ∀ t, T'.pl.Agrad 0 t = T'.pl.base.A0 := by
    intro t
    have hTh0 : T'.pl.Theta 0 t = T'.pl.base.Theta0 := by simp [Tower.TowerData.Theta]
    have hxi : T'.pl.xi 0 t = T'.pl.base.N0 • frameE2 (T'.pl.ψ t) := by
      simp [Tower.TowerData.xi, Tower.TowerData.N, Tower.TowerData.xiN]
    unfold Tower.TowerData.Agrad
    rw [hTh0, hxi, norm_smul, Real.norm_of_nonneg hN0.le, hfn, mul_one, Tower.BaseParams.Theta0,
        abs_neg, abs_div,
      abs_of_pos (by linarith), abs_of_pos hN0, div_mul_cancel₀ _ hN0.ne']
  have hϖ : T'.pl.varpiS 0 = ψ₀ * σ₀ := by unfold Tower.TowerData.varpiS; rw [hAg]
  have hϖpos : 0 < ψ₀ * σ₀ := mul_pos hψ₀pos hσ₀pos
  have hofSlow : ∀ s, T'.pl.ofSlow 0 s = ms + s / (ψ₀ * σ₀) := fun s ↦ by
    unfold Tower.TowerData.ofSlow; rw [hϖ]
  have hslow : T'.pl.slow 0 t₁ = ψ₀ * σ₀ * (t₁ - ms) := by unfold Tower.TowerData.slow; rw [hAg]
  have hfrz := base_reduced_ring_s_lit3_4_aux_frozen Cg b K hK χ₀ hχ η T₀ T' c t₁ hrun hB' hreg hms
  set Lf : ℝ → ℝ := fun t ↦ inner ℝ (perp (T'.pl.xiN 1 t)) (T'.pl.xiN 0 t) with hLf
  have hLb : ∀ t ∈ Icc 0 t₁, |Lf t - 1| ≤ εL := fun t ht ↦ hlev t ht
  have hLhalf : ∀ t ∈ Icc 0 t₁, 1 / 2 ≤ Lf t := fun t ht ↦ by
    have := (abs_le.1 (hLb t ht)).1; linarith
  have hLne : ∀ t ∈ Icc 0 t₁, Lf t ≠ 0 := fun t ht ↦ by have := hLhalf t ht; positivity
  have hC : ∀ t, T'.pl.childC 0 t = ψ₀ * inner ℝ (T'.pl.xiN 1 t) (frameE2 (T'.pl.ψ t)) / Lf t := by
    intro t
    change _ = ψ₀ * inner ℝ (T'.pl.xiN 1 t) (frameE2 (T'.pl.ψ t)) / inner ℝ (perp (T'.pl.xiN 1 t))
        (T'.pl.xiN 0 t)
    unfold Tower.TowerData.childC
    rw [show (0 : ℕ) + 1 = 1 from rfl, ← hψ₀def, hn0, inv_one, one_smul, hx0, mul_div_assoc]
  have hLms : Lf ms = 1 := by
    obtain ⟨-, -, h0, h1⟩ := hfrz ms ⟨hms0, le_rfl⟩
    change inner ℝ (perp (T'.pl.xiN 1 ms)) (T'.pl.xiN 0 ms) = 1
    rw [h0, h1]; simp [perp, e]
  have hCms : T'.pl.childC 0 ms = 0 := by
    obtain ⟨_, -, h0, h1⟩ := hfrz ms ⟨hms0, le_rfl⟩
    rw [hC, h1, ← hx0, h0]; simp [e, EuclideanSpace.inner_single_left]
  have hOm0ms : T'.pl.Om0 ms = 0 := (hfrz ms ⟨hms0, le_rfl⟩).2.1
  have hAf4 : T'.pl.Aflat4 1 = T'.pl.base.A0 := by
    have hTh : (T'.pl.bg 1 0).Th 0 = fun x ↦ b.Gam0 T'.pl.base Pr.f x := by
      funext x
      change T'.pl.Thlt 1 (min 0 0) x = _
      unfold Tower.TowerData.Thlt
      rw [Finset.sum_range_one, min_self, hB'.gam0_init]
    unfold Tower.TowerData.Aflat4 Tower.TowerData.Glt Layer.Background.G
    rw [htIn, hTh, base_prefix_data_ring_aux_pd_core T'.pl.base _ 0
        (base_prefix_data_ring_aux_Gam0_near Pr b T'.pl.base) 0,
      base_prefix_data_ring_aux_pd_core T'.pl.base _ 0
        (base_prefix_data_ring_aux_Gam0_near Pr b T'.pl.base) 1]
    have : ((T'.pl.base.Theta0 * T'.pl.base.N0 * (e 0 : R2) 1) • (e 0 : R2) +
        (T'.pl.base.Theta0 * T'.pl.base.N0 * (e 1 : R2) 1) • (e 1 : R2)) =
          (-T'.pl.base.A0) • e 1 := by
      rw [hΘN]; ext i; fin_cases i <;> simp [e]
    rw [this, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
    simp [e, PiLp.norm_single]
  have hlam0 : T'.pl.levelScale 0 = 1 := by
    unfold Tower.TowerData.levelScale
    rw [show (0 : ℕ) + 1 = 1 from rfl, hAg, hAf4, hn0, inv_one, one_smul]
    change σ₀ / (σ₀ * Lf ms) = 1
    rw [hLms, mul_one, div_self hσ₀pos.ne']
  have hinit : T'.pl.zOf 0 0 = rsInit (T'.pl.psi0 1) 0 (T'.pl.growth 1 (T'.pl.manStart 1))
      (Real.tanh (Real.sqrt (b.kapC * T'.pl.base.A0) * T'.pl.manStart 1) *
        T'.pl.growth 1 (T'.pl.manStart 1)) := by
    obtain ⟨hg, hw⟩ := hB'.free_growth ms ⟨hms0, le_rfl⟩
    have hof0 : T'.pl.ofSlow 0 0 = ms := by rw [hofSlow]; simp
    have hV : T'.pl.whatD 1 ms = Real.tanh (Real.sqrt (b.kapC * T'.pl.base.A0) * ms) *
        T'.pl.growth 1 ms := by
      rw [hw, hg, Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ (Real.cosh_pos _).ne']
    have hΩ : T'.pl.Omega 0 = T'.pl.Om0 := by funext t; simp [Tower.TowerData.Omega]
    unfold Tower.TowerData.zOf rsInit
    rw [show (0 : ℕ) + 1 = 1 from rfl, ← hmsdef, hof0, hCms, hlam0, hV, hΩ, sub_self,
        zero_div, mul_one, mul_zero]
  have hμ0 : 0 ≤ μbar := (abs_nonneg _).trans (hμ 0 ⟨le_rfl, h01.le⟩).1
  have hκb0 : 0 ≤ κbar := (abs_nonneg _).trans (hκr 0 ⟨le_rfl, h01.le⟩)
  have hεR0 : 0 ≤ εR := by nlinarith [mul_nonneg hμ0 h01.le]
  have hηR0 : 0 ≤ ηR := by
    have : 0 ≤ 8 * Bξ * (1 + 2 * Bξ) * εD / σ₀ := by positivity
    nlinarith [mul_nonneg hμ0 h01.le]
  rcases eq_or_lt_of_le hms with hmt | hmt
  · have hS0 : T'.pl.slow 0 t₁ = 0 := by rw [hslow, ← hmt, sub_self, mul_zero]
    refine ⟨ReducedSystem.Dressing.trivial,
        ⟨contDiff_const, contDiff_const, contDiff_const, contDiff_const, contDiff_const⟩,
      ⟨fun s ↦ by simp [ReducedSystem.Dressing.trivial, hεR0], fun s ↦ by
        simp [ReducedSystem.Dressing.trivial, hεR0],
        fun s ↦ by simp [ReducedSystem.Dressing.trivial, hεR0], fun s ↦ rfl, fun s ↦ by
          simp [ReducedSystem.Dressing.trivial, hηR0]⟩,
      ⟨?_, fun s hs ↦ ?_⟩, hinit⟩
    · rw [hS0, Icc_self]; exact continuousOn_singleton _ _
    · rw [hS0] at hs; exact absurd hs.1 (not_lt.2 hs.2.le)
  have hSpos : 0 < T'.pl.slow 0 t₁ := by rw [hslow]; exact mul_pos hϖpos (by linarith)
  set X : ℝ := μbar * t₁ + κbar + εL + κδ
  have hX0 : 0 ≤ X := by have := mul_nonneg hμ0 h01.le; positivity
  set Y : ℝ := 6 * (μbar * t₁) + 2 * Bξ * (1 + 2 * Bξ) * εD / σ₀ with hYdef
  have hY0 : 0 ≤ Y := by have := mul_nonneg hμ0 h01.le; positivity
  have hY4 : 4 * Y ≤ ηR := by
    have : 4 * Y = 4 * μbar * t₁ * 6 + 8 * Bξ * (1 + 2 * Bξ) * εD / σ₀ := by rw [hYdef]; ring
    linarith
  obtain ⟨R, hR, -⟩ := hreal 1 le_rfl le_rfl
  obtain ⟨hwf, hμc, hGc, -⟩ :=
    nbg_regular_along_run g b.kapC Pr K hK χ₀ hχ η b T₀ T' 0 c (1 / 80) _ _ t₁ hrun hreg
    1 le_rfl le_rfl (by rw [htIn]; exact h01)
  rw [htIn] at hμc hGc
  have hIccB : Icc (T'.nbg 1 t₁).tIn (T'.nbg 1 t₁).τ = Icc 0 t₁ := by
    rw [show (T'.nbg 1 t₁).tIn = T'.pl.tIn 1 from rfl, htIn]; rfl
  have htr := (K1_xiN_transport_ring T' 1 t₁ R hR hwf).1
  rw [htIn] at htr
  have hxi1 : ∀ u ∈ Icc 0 t₁, HasDerivWithinAt (T'.pl.xiN 1)
      (-(ContinuousLinearMap.adjoint ((T'.nbg 1 t₁).D u)) (T'.pl.xiN 1 u)) (Icc 0 t₁) u := by
    intro u hu
    have h := htr u hu
    simp only [] at h
    rw [← (K0c_nbg_clamp T' 1 t₁ u hu.2).1] at h
    exact h
  have hnode1 : T'.node 1 0 = 0 := by
    have h := hNK.insert 1 le_rfl le_rfl (by rw [htIn]; exact h01.le)
    rw [htIn, hB'.xc_zero] at h; exact h
  have hAflat : (T'.nbg 1 t₁).Aflat = T'.pl.base.A0 :=
    base_reduced_ring_s_lit3_4_aux_habAflat Cg b T'.pl.base T' hB' rfl hnode1 t₁ h01.le htIn
  have hσB : (T'.nbg 1 t₁).sigma b.kapC = σ₀ := by
    have hAeq : Layer.Background.Aflat (T'.nbg 1 t₁).toBackground = T'.pl.base.A0 := hAflat
    unfold Layer.Background.sigma; rw [hAeq]
  have hψdiff : ∀ u ∈ Icc 0 t₁, DifferentiableAt ℝ T'.pl.ψ u := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with h1 | h1
    · rw [← h1]; exact hdiff0
    rcases eq_or_lt_of_le hu.2 with h2 | h2
    · rw [h2]; exact hdifft₁
    exact ((hsmooth.differentiableOn (by simp)) u hu).differentiableAt (Icc_mem_nhds h1 h2)
  set cGf : ℝ → ℝ := fun t ↦
      inner ℝ ((T'.nbg 1 t₁).G t) (T'.pl.xiN 0 t) / (T'.pl.base.Theta0 * T'.pl.base.N0) with hcGf
  have hΘN0 : T'.pl.base.Theta0 * T'.pl.base.N0 ≠ 0 := by rw [hΘN]; linarith
  have hcG : ∀ u ∈ Icc 0 t₁, |cGf u - 1| ≤ κδ ∧
      (T'.nbg 1 t₁).G u = (cGf u * (T'.pl.base.Theta0 * T'.pl.base.N0)) • T'.pl.xiN 0 u := by
    intro u hu
    obtain ⟨cG, hcG1, hG⟩ := hGnode u hu
    have hval : cGf u = cG := by
      simp only [hcGf]
      rw [hG, real_inner_smul_left, real_inner_self_eq_norm_sq, hn0, one_pow, mul_one,
          mul_div_assoc, div_self hΘN0, mul_one]
    rw [hval]; exact ⟨hcG1, hG⟩
  have hreads : ∀ u ∈ Icc 0 t₁,
      R.ac u = cGf u / Lf u * Real.exp ((T'.nbg 1 t₁).imu u) *
        (ψ₀ ^ 2 / feedDen ψ₀ (T'.pl.childC 0 u)) ∧
      R.bc u = Lf u * ((T'.nbg 1 t₁).kappaC u / b.kapC) * Real.exp (-(T'.nbg 1 t₁).imu u) *
        (Real.cos (T'.pl.ψ u) - T'.pl.childC 0 u / ψ₀ * Real.sin (T'.pl.ψ u)) := by
    intro u hu
    have h := base_reduced_ring_s_lit3_4_aux_habreads b T' t₁ htIn hAflat R hR u hu (cGf u)
        (hcG u hu).2 (hLne u hu)
      hψ₀pos.ne' hκ
    exact ⟨h.1, h.2.1⟩
  have hRt : ∀ u ∈ Icc 0 t₁, T'.pl.growth 1 u = (R.Rtil u 0 (e 0)) 0 ∧
      T'.pl.whatD 1 u = (R.Rtil u 0 (e 0)) 1 := by
    intro u hu
    have h := hR.Rtil_eq 0 (by rw [htIn]; exact ⟨le_rfl, h01.le⟩) u (by rw [htIn]; exact hu)
    unfold Tower.TowerData.growth Tower.TowerData.whatD
    rw [htIn, ← h]; exact ⟨rfl, rfl⟩
  have hGrd : ∀ u ∈ Icc 0 t₁,
      HasDerivWithinAt (T'.pl.growth 1) (σ₀ * (R.ac u * T'.pl.whatD 1 u)) (Icc 0 t₁) u ∧
      HasDerivWithinAt (T'.pl.whatD 1) (σ₀ * (R.bc u * T'.pl.growth 1 u)) (Icc 0 t₁) u := by
    intro u hu
    have hμc' : ContinuousOn (T'.nbg 1 t₁).mu (Icc (T'.nbg 1 t₁).tIn (T'.nbg 1 t₁).τ) := by
      rw [hIccB]; exact hμc
    obtain ⟨h1, h2⟩ := base_reduced_ring_s_lit3_4_aux_rtil R hμc'
      (by rw [show (T'.nbg 1 t₁).tIn = T'.pl.tIn 1 from rfl, htIn]; exact h01.le) u
        (by rw [hIccB]; exact hu)
    rw [hIccB, hσB, show (T'.nbg 1 t₁).tIn = (0 : ℝ) from htIn] at h1 h2
    refine ⟨(h1.congr_of_mem (fun s hs ↦ (hRt s hs).1) hu).congr_deriv (by rw [← (hRt u hu).2]),
      (h2.congr_of_mem (fun s hs ↦ (hRt s hs).2) hu).congr_deriv (by rw [← (hRt u hu).1])⟩
  set Fψ : ℝ → ℝ := fun τ ↦ Real.sin (T'.pl.ψ (max 0 (min τ t₁))) with hFψ
  have hclmem : ∀ τ, max 0 (min τ t₁) ∈ Icc 0 t₁ :=
    fun τ ↦ ⟨le_max_left _ _, max_le h01.le (min_le_right _ _)⟩
  have hclid : ∀ τ ∈ Icc 0 t₁, max 0 (min τ t₁) = τ := fun τ hτ ↦ by
    rw [min_eq_left hτ.2, max_eq_right hτ.1]
  have hFc : Continuous Fψ :=
    Real.continuous_sin.comp (hsmooth.continuousOn.comp_continuous
      (continuous_const.max (continuous_id.min continuous_const)) hclmem)
  have hFeq : ∀ τ ∈ Icc 0 t₁, Fψ τ = Real.sin (T'.pl.ψ τ) := fun τ hτ ↦ by
    simp only [hFψ, hclid τ hτ]
  have hOmd : ∀ u ∈ Icc 0 t₁,
      HasDerivWithinAt T'.pl.Om0 (b.kapC * T'.pl.base.A0 * Real.sin (T'.pl.ψ u)) (Icc 0 t₁) u := by
    intro u hu
    have hG : HasDerivAt (fun x ↦ b.kapC * T'.pl.base.A0 * ∫ τ in (0 : ℝ)..x, Fψ τ)
        (b.kapC * T'.pl.base.A0 * Fψ u) u :=
      ((hFc.integral_hasStrictDerivAt 0 u).hasDerivAt).const_mul _
    have heqOn : ∀ x ∈ Icc 0 t₁, (b.kapC * T'.pl.base.A0 * ∫ τ in (0 : ℝ)..x, Fψ τ) =
        T'.pl.Om0 x := by
      intro x hx
      unfold Tower.TowerData.Om0
      rw [intervalIntegral.integral_congr (fun τ hτ ↦ by
        have hτ' : τ ∈ Icc (0 : ℝ) t₁ := by
          rw [uIcc_of_le hx.1] at hτ; exact ⟨hτ.1, hτ.2.trans hx.2⟩
        exact hFeq τ hτ')]
    rw [← hFeq u hu]
    exact hG.hasDerivWithinAt.congr (fun x hx ↦ (heqOn x hx).symm) (heqOn u hu).symm
  set f2 : ℝ → R2 := fun t ↦ frameE2 (T'.pl.ψ t) with hf2
  set Ef : ℝ → (R2 →L[ℝ] R2) := fun t ↦ (T'.nbg 1 t₁).D t - ((deriv T'.pl.ψ t) • Evolution.Jop +
      (T'.pl.Om0 t) • ContinuousLinearMap.smulRight (innerSL ℝ (f2 t)) (perp (f2 t))) with hEf
  set af : ℝ → ℝ := fun t ↦ inner ℝ (T'.pl.xiN 1 t) (Ef t (f2 t)) with haf
  set bf : ℝ → ℝ := fun t ↦ inner ℝ (T'.pl.xiN 1 t) (Ef t (perp (f2 t)))
  have hJJ : Evolution.Jop = Tower.Jop := by
    ext v i; rw [Evolution.Cof_deriv_along_aux_Jop_apply,
        BoussinesqBlowup.TowerEstimates.classM_rates_J_aux]
  have hself : ∀ u, inner ℝ (f2 u) (f2 u) = 1 := fun u ↦ by
    rw [real_inner_self_eq_norm_sq, hfn, one_pow]
  have hCd : ∀ u ∈ Icc 0 t₁, HasDerivWithinAt (T'.pl.childC 0)
      (ψ₀ * T'.pl.Om0 u - (ψ₀ * af u + T'.pl.childC 0 u * bf u) / Lf u) (Icc 0 t₁) u := by
    intro u hu
    set d : ℝ := deriv T'.pl.ψ u with hd
    have h0 : HasDerivWithinAt f2 (d • perp (f2 u)) (Icc 0 t₁) u :=
      (Tower.base_drive_level_aux_frameE2_hasDerivAt (hψdiff u hu).hasDerivAt).hasDerivWithinAt
    have h1 := hxi1 u hu
    have h1p : HasDerivWithinAt (fun s ↦ perp (T'.pl.xiN 1 s))
        (perp (-(ContinuousLinearMap.adjoint ((T'.nbg 1 t₁).D u)) (T'.pl.xiN 1 u)))
          (Icc 0 t₁) u := by
      have := Tower.Jop.hasFDerivAt.comp_hasDerivWithinAt u h1
      refine (this.congr_of_eventuallyEq ?_ ?_).congr_deriv ?_
      · exact Filter.Eventually.of_forall fun s ↦
            (BoussinesqBlowup.TowerEstimates.classM_rates_J_aux _).symm
      · exact (BoussinesqBlowup.TowerEstimates.classM_rates_J_aux _).symm
      · rw [BoussinesqBlowup.TowerEstimates.classM_rates_J_aux]
    have hn := h1.inner ℝ h0
    have hℓ := h1p.inner ℝ h0
    have hDsplit : (T'.nbg 1 t₁).D u = d • Tower.Jop +
        (T'.pl.Om0 u) • ContinuousLinearMap.smulRight (innerSL ℝ (f2 u)) (perp (f2 u)) + Ef u := by
      simp only [hEf, hd, hJJ]; abel
    obtain ⟨hn', hℓ'⟩ := base_reduced_ring_s_lit3_4_aux_nl (T'.pl.xiN 1 u) (f2 u) d
        (T'.pl.Om0 u) (Ef u)
      ((T'.nbg 1 t₁).D u) hDsplit (hself u)
    have hlevu : inner ℝ (perp (T'.pl.xiN 1 u)) (frameE2 (T'.pl.ψ u)) = Lf u := by
      simp only [hLf, hx0]
    have hf2u : f2 u = frameE2 (T'.pl.ψ u) := rfl
    obtain ⟨-, -, -, hperp⟩ :=
      base_reduced_ring_s_lit3_4_aux_coords (T'.pl.xiN 1 u) (T'.pl.ψ u) ψ₀ (T'.pl.childC 0 u) (Lf u)
      hψ₀pos.ne' (hLne u hu) hlevu (hC u)
    have hcrow := base_reduced_ring_s_lit3_4_aux_crow (n := fun s ↦ inner ℝ (T'.pl.xiN 1 s) (f2 s))
      (ℓ := fun s ↦ inner ℝ (perp (T'.pl.xiN 1 s)) (f2 s)) ψ₀ (T'.pl.Om0 u) (af u) (bf u) hn hℓ
      (by show inner ℝ (perp (T'.pl.xiN 1 u)) (f2 u) ≠ 0; rw [hf2u, hlevu]; exact hLne u hu)
      (by rw [add_comm, hn', hf2u, hperp]; show _ =
           T'.pl.Om0 u * inner ℝ (perp (T'.pl.xiN 1 u)) (frameE2 (T'.pl.ψ u)) - af u
          rw [hlevu]; simp only [haf, hf2u]; ring)
      (by rw [add_comm, hℓ'])
    have hCfun : ∀ s ∈ Icc 0 t₁, T'.pl.childC 0 s =
        ψ₀ * inner ℝ (T'.pl.xiN 1 s) (f2 s) / inner ℝ (perp (T'.pl.xiN 1 s)) (f2 s) :=
      fun s _ ↦ by rw [hC s]; simp only [hLf, hf2, hx0]
    refine (hcrow.congr_of_mem (fun s hs ↦ hCfun s hs) hu).congr_deriv ?_
    show _ = ψ₀ * T'.pl.Om0 u - (ψ₀ * af u + T'.pl.childC 0 u * bf u) / Lf u
    rw [hCfun u hu, hf2u, ← hlevu]
  have hEn : ∀ u ∈ Icc 0 t₁, ‖Ef u‖ ≤ εD := fun u hu ↦ hE u hu
  have hab : ∀ u ∈ Icc 0 t₁, |af u| ≤ Bξ * εD ∧ |bf u| ≤ Bξ * εD := by
    intro u hu
    have hpn : ‖perp (f2 u)‖ = 1 := by rw [frame2D_facts_aux_norm_perp]; exact hfn u
    have key : ∀ v : R2, ‖v‖ = 1 → |inner ℝ (T'.pl.xiN 1 u) (Ef u v)| ≤ Bξ * εD := by
      intro v hv
      calc |inner ℝ (T'.pl.xiN 1 u) (Ef u v)| ≤
            ‖T'.pl.xiN 1 u‖ * ‖Ef u v‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖T'.pl.xiN 1 u‖ * (‖Ef u‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left ((Ef u).le_opNorm _) (norm_nonneg _)
        _ = ‖T'.pl.xiN 1 u‖ * ‖Ef u‖ := by rw [hv, mul_one]
        _ ≤ Bξ * εD := mul_le_mul (hξ u hu) (hEn u hu) (norm_nonneg _) (by linarith)
    exact ⟨key _ (hfn u), key _ hpn⟩
  have hCb : ∀ u ∈ Icc 0 t₁, |T'.pl.childC 0 u| ≤ 2 * ψ₀ * Bξ := by
    intro u hu
    rw [hC u, abs_div, abs_mul, abs_of_pos hψ₀pos, div_le_iff₀ (abs_pos.2 (hLne u hu))]
    have h1 : |inner ℝ (T'.pl.xiN 1 u) (frameE2 (T'.pl.ψ u))| ≤ Bξ := by
      calc |inner ℝ (T'.pl.xiN 1 u) (frameE2 (T'.pl.ψ u))| ≤
            ‖T'.pl.xiN 1 u‖ * ‖frameE2 (T'.pl.ψ u)‖ := abs_real_inner_le_norm _ _
        _ ≤ Bξ := by rw [hfn, mul_one]; exact hξ u hu
    have h2 : 1 / 2 ≤ |Lf u| := (hLhalf u hu).trans (le_abs_self _)
    calc ψ₀ * |inner ℝ (T'.pl.xiN 1 u) (frameE2 (T'.pl.ψ u))| ≤
          ψ₀ * Bξ := mul_le_mul_of_nonneg_left h1 hψ₀pos.le
      _ = 2 * ψ₀ * Bξ * (1 / 2) := by ring
      _ ≤ 2 * ψ₀ * Bξ * |Lf u| := mul_le_mul_of_nonneg_left h2 (by positivity)
  set ηf : ℝ → ℝ := fun t ↦ -((ψ₀ * af t + T'.pl.childC 0 t * bf t) / Lf t) / (ψ₀ * σ₀) with hηf
  have hηb : ∀ u ∈ Icc 0 t₁, |ηf u| ≤ 2 * Bξ * (1 + 2 * Bξ) * εD / σ₀ := by
    intro u hu
    have h := base_reduced_ring_s_lit3_4_aux_crow_bound ψ₀ (af u) (bf u) (T'.pl.childC 0 u) (Lf u)
        Bξ εD hψ₀pos.le hBξ hεD
      (hab u hu).1 (hab u hu).2 (hCb u hu) (hLhalf u hu)
    simp only [hηf]
    rw [abs_div, abs_neg, abs_of_pos hϖpos, div_le_iff₀ hϖpos]
    calc |(ψ₀ * af u + T'.pl.childC 0 u * bf u) / Lf u| ≤ 2 * ψ₀ * Bξ * εD * (1 + 2 * Bξ) := h
      _ = 2 * Bξ * (1 + 2 * Bξ) * εD / σ₀ * (ψ₀ * σ₀) := by field_simp
  have hItop : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have cψ : ContDiffOn ℝ 1 T'.pl.ψ (Icc 0 t₁) := hsmooth.of_le hItop
  have hfrC : ContDiff ℝ 1 frameE2 := by unfold frameE2; fun_prop
  have cf2 : ContDiffOn ℝ 1 f2 (Icc 0 t₁) := hfrC.comp_contDiffOn cψ
  have hperpJ : (fun v : R2 ↦ perp v) = fun v ↦ Tower.Jop v :=
    funext fun v ↦ (BoussinesqBlowup.TowerEstimates.classM_rates_J_aux v).symm
  have cperp : ContDiff ℝ 1 (fun v : R2 ↦ perp v) := by rw [hperpJ]; exact Tower.Jop.contDiff
  have hM : 1 ≤ (T'.pl.P 1).M := by
    unfold Layer.LayerParams.M; exact Nat.one_le_ceil_iff.2
        (by have := (T'.pl.P 1).β_pos; positivity)
  have cξ1 : ContDiffOn ℝ 1 (T'.pl.xiN 1) (Icc 0 t₁) := by
    have h := base_reduced_ring_s_cyl_7_aux_xiN_C1 (T'.nbg 1 t₁) hwf hM R
    rw [hIccB] at h
    exact h.congr fun t ht ↦ hR.xiN_eq t (by rw [htIn]; exact ht)
  have cx0 : ContDiffOn ℝ 1 (T'.pl.xiN 0) (Icc 0 t₁) := cf2.congr fun t _ ↦ hx0 t
  have cL : ContDiffOn ℝ 1 Lf (Icc 0 t₁) := (cperp.comp_contDiffOn cξ1).inner ℝ cx0
  have cn : ContDiffOn ℝ 1 (fun t ↦ inner ℝ (T'.pl.xiN 1 t) (f2 t)) (Icc 0 t₁) := cξ1.inner ℝ cf2
  have cC : ContDiffOn ℝ 1 (T'.pl.childC 0) (Icc 0 t₁) :=
    ((contDiffOn_const.mul cn).div cL hLne).congr fun t _ ↦ hC t
  have cD : ContDiffOn ℝ 1 (fun t ↦ (T'.nbg 1 t₁).D t) (Icc 0 t₁) := by
    have h := base_reduced_ring_s_cyl_7_aux_D_C1 (T'.nbg 1 t₁) hwf; rw [hIccB] at h; exact h
  have cG : ContDiffOn ℝ 1 (fun t ↦ (T'.nbg 1 t₁).G t) (Icc 0 t₁) := by
    have h := base_reduced_ring_s_cyl_7_aux_G_C1 (T'.nbg 1 t₁) hwf; rw [hIccB] at h; exact h
  have cimu : ContDiffOn ℝ 1 (T'.nbg 1 t₁).imu (Icc 0 t₁) := by
    have hμc' : ContinuousOn (T'.nbg 1 t₁).mu (Icc (T'.nbg 1 t₁).tIn (T'.nbg 1 t₁).τ) := by
      rw [hIccB]; exact hμc
    have h := base_reduced_ring_s_cyl_7_aux_imu_C1 (T'.nbg 1 t₁) hμc'
      (by rw [show (T'.nbg 1 t₁).tIn = T'.pl.tIn 1 from rfl, htIn]; exact h01)
    rw [hIccB] at h; exact h
  have hdw : ∀ t ∈ Icc 0 t₁, derivWithin T'.pl.ψ (Icc 0 t₁) t = deriv T'.pl.ψ t := fun t ht ↦
    (hψdiff t ht).derivWithin (uniqueDiffOn_Icc h01 t ht)
  have hψ2 : ContDiffOn ℝ 2 T'.pl.ψ (Icc 0 t₁) := hsmooth.of_le (WithTop.coe_le_coe.mpr le_top)
  have h12 : (1 : WithTop ℕ∞) + 1 ≤ 2 := by norm_num
  have cdψ : ContDiffOn ℝ 1 (fun t ↦ deriv T'.pl.ψ t) (Icc 0 t₁) :=
    (hψ2.derivWithin (uniqueDiffOn_Icc h01) (m := 1) h12).congr fun t ht ↦ (hdw t ht).symm
  have cOm : ContDiffOn ℝ 1 T'.pl.Om0 (Icc 0 t₁) :=
    Tower.reduced_dressed_prefix_aux_smooth_C1 h01 hOmd
      (continuousOn_const.mul (Real.continuous_sin.comp_continuousOn hsmooth.continuousOn))
  have ccG : ContDiffOn ℝ 1 cGf (Icc 0 t₁) := (cG.inner ℝ cx0).div_const _
  have hEap : ∀ t (v : R2), Ef t v = (T'.nbg 1 t₁).D t v -
      ((deriv T'.pl.ψ t) • Tower.Jop v + (T'.pl.Om0 t * inner ℝ (f2 t) v) • perp (f2 t)) := by
    intro t v
    simp only [hEf, hJJ, sub_apply, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul]
  have cEv : ∀ w : ℝ → R2, ContDiffOn ℝ 1 w (Icc 0 t₁) →
      ContDiffOn ℝ 1 (fun t ↦ Ef t (w t)) (Icc 0 t₁) := by
    intro w hw
    have h : ContDiffOn ℝ 1 (fun t ↦ (T'.nbg 1 t₁).D t (w t) -
        ((deriv T'.pl.ψ t) • Tower.Jop (w t) + (T'.pl.Om0 t * inner ℝ (f2 t) (w t)) • perp (f2 t)))
          (Icc 0 t₁) :=
      (cD.clm_apply hw).sub ((cdψ.smul (Tower.Jop.contDiff.comp_contDiffOn hw)).add
        ((cOm.mul (cf2.inner ℝ hw)).smul (cperp.comp_contDiffOn cf2)))
    exact h.congr fun t _ ↦ hEap t (w t)
  have caf : ContDiffOn ℝ 1 af (Icc 0 t₁) := cξ1.inner ℝ (cEv f2 cf2)
  have cbf : ContDiffOn ℝ 1 bf (Icc 0 t₁) := cξ1.inner ℝ (cEv _ (cperp.comp_contDiffOn cf2))
  set e2f : ℝ → ℝ := fun t ↦ cGf t / Lf t * Real.exp ((T'.nbg 1 t₁).imu t) - 1 with he2f
  set e3f : ℝ → ℝ := fun t ↦
      Lf t * ((T'.nbg 1 t₁).kappaC t / b.kapC) * Real.exp (-(T'.nbg 1 t₁).imu t) - 1 with he3f
  have ce2 : ContDiffOn ℝ 1 e2f (Icc 0 t₁) :=
    (((ccG.div cL hLne).mul (Real.contDiff_exp.comp_contDiffOn cimu))).sub contDiffOn_const
  have ce3 : ContDiffOn ℝ 1 e3f (Icc 0 t₁) :=
    ((cL.mul (hκC1.div_const _)).mul (Real.contDiff_exp.comp_contDiffOn cimu.neg)).sub
      contDiffOn_const
  have cη : ContDiffOn ℝ 1 ηf (Icc 0 t₁) :=
    (((contDiffOn_const.mul caf).add (cC.mul cbf)).div cL hLne).neg.div_const _
  have hb2 : ∀ u ∈ Icc 0 t₁, |e2f u| ≤ 3 * X := by
    intro u hu
    have h := base_reduced_ring_s_lit3_4_aux_dress2 (cGf u) (Lf u) ((T'.nbg 1 t₁).imu u)
        κδ εL (μbar * t₁)
      (hcG u hu).1 (hLb u hu) (hμ u hu).2 hκδ hεL (mul_nonneg hμ0 h01.le) (by linarith)
    exact h.trans (by linarith)
  have hb3 : ∀ u ∈ Icc 0 t₁, |e3f u| ≤ 3 * X := by
    intro u hu
    have h := base_reduced_ring_s_lit3_4_aux_dress3 ((T'.nbg 1 t₁).kappaC u / b.kapC) (Lf u)
        ((T'.nbg 1 t₁).imu u)
      κbar εL (μbar * t₁) (hκr u hu) (hLb u hu) (hμ u hu).2 hκb0 hεL
        (mul_nonneg hμ0 h01.le) (by linarith)
    exact h.trans (by linarith)
  have hbη : ∀ u ∈ Icc 0 t₁, |ηf u| ≤ 3 * Y := by
    intro u hu
    have h1 : 2 * Bξ * (1 + 2 * Bξ) * εD / σ₀ ≤ Y := by rw [hYdef]; linarith [mul_nonneg hμ0 h01.le]
    have h2 : Y ≤ 3 * Y := by linarith
    exact ((hηb u hu).trans h1).trans h2
  have hφ : ∀ s, HasDerivAt (T'.pl.ofSlow 0) (1 / (ψ₀ * σ₀)) s := by
    intro s
    have h : HasDerivAt (fun s : ℝ ↦ ms + s / (ψ₀ * σ₀)) (1 / (ψ₀ * σ₀)) s := by
      have := ((hasDerivAt_id s).div_const (ψ₀ * σ₀)).const_add ms
      simpa using this
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ hofSlow s)
  have hφC : ContDiff ℝ 1 (T'.pl.ofSlow 0) := by
    have : T'.pl.ofSlow 0 = fun s ↦ ms + s / (ψ₀ * σ₀) := funext hofSlow
    rw [this]; fun_prop
  have hφmem : ∀ s ∈ Ioo (0 : ℝ) (T'.pl.slow 0 t₁), T'.pl.ofSlow 0 s ∈ Ioo ms t₁ := by
    intro s hs
    rw [hofSlow]
    constructor
    · have : 0 < s / (ψ₀ * σ₀) := div_pos hs.1 hϖpos; linarith
    · have h2 : s / (ψ₀ * σ₀) < t₁ - ms := by
        rw [div_lt_iff₀ hϖpos]; rw [hslow] at hs; linarith [hs.2]
      linarith
  have hφmemI : ∀ s ∈ Icc (0 : ℝ) (T'.pl.slow 0 t₁), T'.pl.ofSlow 0 s ∈ Icc ms t₁ := by
    intro s hs
    rw [hofSlow]
    constructor
    · have : 0 ≤ s / (ψ₀ * σ₀) := div_nonneg hs.1 hϖpos.le; linarith
    · have h2 : s / (ψ₀ * σ₀) ≤ t₁ - ms := by
        rw [div_le_iff₀ hϖpos]; rw [hslow] at hs; linarith [hs.2]
      linarith
  have hmaps : MapsTo (T'.pl.ofSlow 0) (Icc 0 (T'.pl.slow 0 t₁)) (Icc 0 t₁) :=
    fun s hs ↦ ⟨hms0.trans (hφmemI s hs).1, (hφmemI s hs).2⟩
  have hcomp : ∀ f : ℝ → ℝ, ContDiffOn ℝ 1 f (Icc 0 t₁) →
      ContDiffOn ℝ 1 (fun s ↦ f (T'.pl.ofSlow 0 s)) (Icc 0 (T'.pl.slow 0 t₁)) :=
    fun f hf ↦ hf.comp hφC.contDiffOn hmaps
  obtain ⟨g2, hg2C, hg2eq, hg2b⟩ :=
    base_reduced_ring_s_lit3_4_aux_ext2 (fun s ↦ e2f (T'.pl.ofSlow 0 s)) 0
        (T'.pl.slow 0 t₁) 3 X hSpos hX0
    (hcomp _ ce2) (fun s hs ↦ hb2 _ (hmaps hs))
  obtain ⟨g3, hg3C, hg3eq, hg3b⟩ :=
    base_reduced_ring_s_lit3_4_aux_ext2 (fun s ↦ e3f (T'.pl.ofSlow 0 s)) 0
        (T'.pl.slow 0 t₁) 3 X hSpos hX0
    (hcomp _ ce3) (fun s hs ↦ hb3 _ (hmaps hs))
  obtain ⟨gη, hgηC, hgηeq, hgηb⟩ :=
    base_reduced_ring_s_lit3_4_aux_ext2 (fun s ↦ ηf (T'.pl.ofSlow 0 s)) 0
        (T'.pl.slow 0 t₁) 3 Y hSpos hY0
    (hcomp _ cη) (fun s hs ↦ hbη _ (hmaps hs))
  set dR : ReducedSystem.Dressing := ⟨fun _ ↦ 0, g2, g3, fun _ ↦ 0, gη⟩ with hdR
  have hεRX : (3 + 1) * X ≤ εR := by linarith
  have hηRY : (3 + 1) * Y ≤ ηR := by linarith
  refine ⟨dR, ⟨contDiff_const, hg2C, hg3C, contDiff_const, hgηC⟩,
    ⟨fun s ↦ by simp [hdR, hεR0], fun s ↦ (hg2b s).trans hεRX, fun s ↦
      (hg3b s).trans hεRX, fun s ↦ rfl,
      fun s ↦ (hgηb s).trans hηRY⟩, ⟨?_, fun s hs ↦ ?_⟩, hinit⟩
  · have hcontC : ContinuousOn (T'.pl.childC 0) (Icc 0 t₁) := fun u hu ↦
        (hCd u hu).continuousWithinAt
    have hcontΩ : ContinuousOn T'.pl.Om0 (Icc 0 t₁) := fun u hu ↦ (hOmd u hu).continuousWithinAt
    have hcontG : ContinuousOn (T'.pl.growth 1) (Icc 0 t₁) :=
      fun u hu ↦ (hGrd u hu).1.continuousWithinAt
    have hcontW : ContinuousOn (T'.pl.whatD 1) (Icc 0 t₁) :=
      fun u hu ↦ (hGrd u hu).2.continuousWithinAt
    have hφc : ContinuousOn (T'.pl.ofSlow 0) (Icc 0 (T'.pl.slow 0 t₁)) :=
      fun s _ ↦ (hφ s).continuousAt.continuousWithinAt
    have hΩ : T'.pl.Omega 0 = T'.pl.Om0 := by funext t; simp [Tower.TowerData.Omega]
    rw [continuousOn_pi]
    intro i
    fin_cases i
    · exact (hcontC.comp hφc hmaps).congr (fun s _ ↦ rfl)
    · refine (((hcontΩ.comp hφc hmaps).sub (continuousOn_const (c := T'.pl.Om0 ms))).div_const
          σ₀).congr (fun s _ ↦ ?_)
      change (T'.pl.Omega 0 (T'.pl.ofSlow 0 s) - T'.pl.Omega 0 (T'.pl.manStart (0 + 1))) /
        Real.sqrt (b.kapC * T'.pl.Agrad 0 (T'.pl.manStart (0 + 1))) = _
      rw [hΩ, show (0 : ℕ) + 1 = 1 from rfl, hAg]
      rfl
    · exact (hcontG.comp hφc hmaps).congr (fun s _ ↦ rfl)
    · refine ((continuousOn_const (c := ψ₀)).mul (hcontW.comp hφc hmaps)).congr (fun s _ ↦ ?_)
      change T'.pl.psi0 (0 + 1) * T'.pl.levelScale 0 * T'.pl.whatD (0 + 1) (T'.pl.ofSlow 0 s) = _
      rw [show (0 : ℕ) + 1 = 1 from rfl, hlam0, mul_one]
      rfl
  · set u : ℝ := T'.pl.ofSlow 0 s with hudef
    have huI : u ∈ Ioo ms t₁ := hφmem s hs
    have hu0 : u ∈ Ioo (0 : ℝ) t₁ := ⟨hkms.trans huI.1, huI.2⟩
    have huc : u ∈ Icc (0 : ℝ) t₁ := ⟨hu0.1.le, hu0.2.le⟩
    have hsI : s ∈ Icc (0 : ℝ) (T'.pl.slow 0 t₁) := ⟨hs.1.le, hs.2.le⟩
    have hnhds : Icc (0 : ℝ) t₁ ∈ 𝓝 u := Icc_mem_nhds hu0.1 hu0.2
    have hfd : feedDen ψ₀ (T'.pl.childC 0 u) ≠ 0 := by unfold feedDen; positivity
    have dC : HasDerivAt (fun s ↦ T'.pl.childC 0 (T'.pl.ofSlow 0 s))
        ((ψ₀ * T'.pl.Om0 u - (ψ₀ * af u + T'.pl.childC 0 u * bf u) / Lf u) *
          (1 / (ψ₀ * σ₀))) s := by
      have h := (hCd u huc).hasDerivAt hnhds; rw [hudef] at h; exact h.comp s (hφ s)
    have dΩ : HasDerivAt (fun s ↦ T'.pl.Om0 (T'.pl.ofSlow 0 s))
        (b.kapC * T'.pl.base.A0 * Real.sin (T'.pl.ψ u) * (1 / (ψ₀ * σ₀))) s := by
      have h := (hOmd u huc).hasDerivAt hnhds; rw [hudef] at h; exact h.comp s (hφ s)
    have dG : HasDerivAt (fun s ↦ T'.pl.growth 1 (T'.pl.ofSlow 0 s))
        (σ₀ * (R.ac u * T'.pl.whatD 1 u) * (1 / (ψ₀ * σ₀))) s := by
      have h := (hGrd u huc).1.hasDerivAt hnhds; rw [hudef] at h; exact h.comp s (hφ s)
    have dW : HasDerivAt (fun s ↦ T'.pl.whatD 1 (T'.pl.ofSlow 0 s))
        (σ₀ * (R.bc u * T'.pl.growth 1 u) * (1 / (ψ₀ * σ₀))) s := by
      have h := (hGrd u huc).2.hasDerivAt hnhds; rw [hudef] at h; exact h.comp s (hφ s)
    obtain ⟨hau, hbu⟩ := hreads u huc
    have hg2s : dR.ε₂ s = e2f u := by change g2 s = _; rw [hg2eq s hsI]
    have hg3s : dR.ε₃ s = e3f u := by change g3 s = _; rw [hg3eq s hsI]
    have hgηs : dR.Λ s * (T'.pl.zOf 0 s).C + dR.ηadd s = ηf u := by
      change 0 * _ + gη s = _; rw [zero_mul, zero_add, hgηeq s hsI]
    have hε1s : dR.ε₁ s = 0 := rfl
    have hrs : ∀ (x : St) (p : ℝ), ReducedSystem.dressedRsField ψ₀ dR s p x 0 =
        x.Φ + (dR.Λ s * x.C + dR.ηadd s) ∧
        ReducedSystem.dressedRsField ψ₀ dR s p x 1 = (1 + dR.ε₁ s) * (Real.sin (ψ₀ * p) / ψ₀) ∧
        ReducedSystem.dressedRsField ψ₀ dR s p x 2 = (1 + dR.ε₂ s) * (x.V / feedDen ψ₀ x.C) ∧
        ReducedSystem.dressedRsField ψ₀ dR s p x 3 =
          (1 + dR.ε₃ s) * (BoussinesqBlowup.torque ψ₀ p x.C * x.Θ) :=
      fun x p ↦ ⟨rfl, rfl, rfl, rfl⟩
    have hp : ψ₀ * (T'.pl.ψ (T'.pl.ofSlow 0 s) / ψ₀) = T'.pl.ψ u := by
      rw [← hudef, mul_div_cancel₀ _ hψ₀pos.ne']
    have hΩ : T'.pl.Omega 0 = T'.pl.Om0 := by funext t; simp [Tower.TowerData.Omega]
    have hz0 : ∀ s, T'.pl.zOf 0 s 0 = T'.pl.childC 0 (T'.pl.ofSlow 0 s) := fun s ↦ rfl
    have hz1 : ∀ s, T'.pl.zOf 0 s 1 = (T'.pl.Om0 (T'.pl.ofSlow 0 s) - T'.pl.Om0 ms) / σ₀ :=
      fun s ↦ by
      change (T'.pl.Omega 0 (T'.pl.ofSlow 0 s) - T'.pl.Omega 0 (T'.pl.manStart (0 + 1))) /
        Real.sqrt (b.kapC * T'.pl.Agrad 0 (T'.pl.manStart (0 + 1))) = _
      rw [hΩ, show (0 : ℕ) + 1 = 1 from rfl, hAg]
    have hz2 : ∀ s, T'.pl.zOf 0 s 2 = T'.pl.growth 1 (T'.pl.ofSlow 0 s) := fun s ↦ rfl
    have hz3 : ∀ s, T'.pl.zOf 0 s 3 = ψ₀ * T'.pl.whatD 1 (T'.pl.ofSlow 0 s) := fun s ↦ by
      change T'.pl.psi0 (0 + 1) * T'.pl.levelScale 0 * T'.pl.whatD (0 + 1) (T'.pl.ofSlow 0 s) = _
      rw [show (0 : ℕ) + 1 = 1 from rfl, hlam0, mul_one]
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · change HasDerivAt (fun s ↦ T'.pl.zOf 0 s 0)
          (ReducedSystem.dressedRsField ψ₀ dR s
            (T'.pl.ψ (T'.pl.ofSlow 0 s) / ψ₀) (T'.pl.zOf 0 s) 0) s
      rw [(hrs _ _).1, hgηs, show (T'.pl.zOf 0 s).Φ = T'.pl.zOf 0 s 1 from rfl, hz1,
          ← hudef, hOm0ms, sub_zero]
      have hv : T'.pl.Om0 u / σ₀ + ηf u =
          (ψ₀ * T'.pl.Om0 u - (ψ₀ * af u + T'.pl.childC 0 u * bf u) / Lf u) * (1 / (ψ₀ * σ₀)) := by
        simp only [hηf]; field_simp; ring
      rw [hv]
      exact dC.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ hz0 s)
    · change HasDerivAt (fun s ↦ T'.pl.zOf 0 s 1)
          (ReducedSystem.dressedRsField ψ₀ dR s
            (T'.pl.ψ (T'.pl.ofSlow 0 s) / ψ₀) (T'.pl.zOf 0 s) 1) s
      rw [(hrs _ _).2.1, hp, hε1s, add_zero, one_mul]
      have hv : Real.sin (T'.pl.ψ u) / ψ₀ = b.kapC * T'.pl.base.A0 * Real.sin (T'.pl.ψ u) *
          (1 / (ψ₀ * σ₀)) / σ₀ := by
        rw [← hσ₀sq]; field_simp
      rw [hv]
      exact ((dΩ.sub_const (T'.pl.Om0 ms)).div_const σ₀).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ hz1 s)
    · change HasDerivAt (fun s ↦ T'.pl.zOf 0 s 2)
          (ReducedSystem.dressedRsField ψ₀ dR s
            (T'.pl.ψ (T'.pl.ofSlow 0 s) / ψ₀) (T'.pl.zOf 0 s) 2) s
      rw [(hrs _ _).2.2.1, show (T'.pl.zOf 0 s).V = T'.pl.zOf 0 s 3 from rfl,
          show (T'.pl.zOf 0 s).C = T'.pl.zOf 0 s 0 from rfl,
        hz3, hz0, ← hudef, hg2s]
      have hv : (1 + e2f u) * (ψ₀ * T'.pl.whatD 1 u / feedDen ψ₀ (T'.pl.childC 0 u)) =
          σ₀ * (R.ac u * T'.pl.whatD 1 u) * (1 / (ψ₀ * σ₀)) := by
        rw [hau]; simp only [he2f]; field_simp; ring
      rw [hv]
      exact dG.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ hz2 s)
    · change HasDerivAt (fun s ↦ T'.pl.zOf 0 s 3)
          (ReducedSystem.dressedRsField ψ₀ dR s
            (T'.pl.ψ (T'.pl.ofSlow 0 s) / ψ₀) (T'.pl.zOf 0 s) 3) s
      rw [(hrs _ _).2.2.2, show (T'.pl.zOf 0 s).Θ = T'.pl.zOf 0 s 2 from rfl,
          show (T'.pl.zOf 0 s).C = T'.pl.zOf 0 s 0 from rfl,
        hz2, hz0, ← hudef, hg3s]
      have hv :
          (1 + e3f u) * (BoussinesqBlowup.torque ψ₀ (T'.pl.ψ u / ψ₀)
            (T'.pl.childC 0 u) * T'.pl.growth 1 u) =
          ψ₀ * (σ₀ * (R.bc u * T'.pl.growth 1 u) * (1 / (ψ₀ * σ₀))) := by
        rw [hbu]; simp only [he3f]; unfold BoussinesqBlowup.torque;
            rw [mul_div_cancel₀ _ hψ₀pos.ne']; field_simp; ring
      rw [hv]
      exact (dW.const_mul ψ₀).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ hz3 s)

end EulerBlowup.Ring.Tower
