/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.CompactifiedTrig
public import PDE.CoordinateSystems.Spherical.CompactifiedField
public import PDE.CoordinateSystems.RadialCompactification

/-!
# The operator tables as frame components

For velocity tables `U` and a pressure table `P` over `ℝ`, `field s U` is the axisymmetric field
whose frame components at the point of radius `s tan β` and polar angle `θ` are `cos β · U k`,
and `pressureField s P` the axisymmetric function with value `cos β · P`. At such a point with
`β ∈ (0, π/2)` and `θ ∈ (0, π)`, the frame components of the drift, the convection, the vector
Laplacian and the pressure gradient, multiplied by `sin β / cos² β`, are the values of the tables
of `CompactifiedTrig` (`inner_frame_drift`, `inner_frame_convection`, `inner_frame_laplacian`,
`inner_frame_pressureGradient`, and `inner_frame_residual` for their combination), and the frame
matrix of the derivative is the gradient table (`inner_frame_fderiv_field`). The proofs evaluate
the compactified spherical-frame formulas and replace every quotient by `sin β` or `sin θ` with
the corresponding quotient table.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.CompactifiedTrig

open PDE.Analysis PDE.Analysis.TrigPoly2 PDE.CoordinateSystems PDE.CoordinateSystems.Spherical Set
open scoped RealInnerProductSpace

variable {Mβ Mθ Kβ Kθ Nβ Nθ : ℕ}

/-- The physical frame components `cos β · U k` as a profile of `(β, θ)`. -/
def profile (U : Fin 3 → TrigPoly2 Mβ Mθ ℝ) (β θ : ℝ) : Fin 3 → ℝ :=
  fun k ↦ Real.cos β * (U k).eval β θ

/-- The physical pressure `cos β · P` as a profile of `(β, θ)`. -/
def pressureProfile (P : TrigPoly2 Mβ Mθ ℝ) (β θ : ℝ) : ℝ := Real.cos β * P.eval β θ

/-- The axisymmetric field with frame components `cos β · U k` at radius `s tan β`. -/
def field (s : ℝ) (U : Fin 3 → TrigPoly2 Mβ Mθ ℝ) : ℝ^3 → ℝ^3 :=
  axisymmetricField (compactifiedProfile s (profile U))

/-- The axisymmetric function with value `cos β · P` at radius `s tan β`. -/
def pressureField (s : ℝ) (P : TrigPoly2 Mβ Mθ ℝ) : ℝ^3 → ℝ :=
  axisymmetricFunction (compactifiedProfile s (pressureProfile P))

/-- The compactified vector profile built from trigonometric tables is smooth to every order. -/
theorem contDiff_profile (U : Fin 3 → TrigPoly2 Mβ Mθ ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (Function.uncurry (profile U)) :=
  contDiff_pi.mpr fun k ↦ (Real.contDiff_cos.comp contDiff_fst).mul (U k).contDiff_eval

/-- The compactified pressure profile built from a trigonometric table is smooth to every order. -/
theorem contDiff_pressureProfile (P : TrigPoly2 Mβ Mθ ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (Function.uncurry (pressureProfile P)) :=
  (Real.contDiff_cos.comp contDiff_fst).mul P.contDiff_eval

variable {s β θ : ℝ}

/-- Off the axis, the inner products with the frame at `(θ, φ)` are the frame coordinates. -/
theorem inner_frame_eq_frameCoords {r : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo 0 Real.pi)
    (φ : ℝ) (v : ℝ^3) (k : Fin 3) : ⟪frame θ φ k, v⟫ = frameCoords (point r θ φ) v k :=
  (congrFun (frameCoords_point hr hθ φ v) k).symm

private theorem sin_ne_zero_of_mem (hβ : β ∈ Ioo 0 (Real.pi / 2)) : Real.sin β ≠ 0 :=
  (Real.sin_pos_of_pos_of_lt_pi hβ.1 (by linarith [hβ.2, Real.pi_pos])).ne'

private theorem cos_ne_zero_of_mem (hβ : β ∈ Ioo 0 (Real.pi / 2)) : Real.cos β ≠ 0 :=
  (Real.cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, Real.pi_pos], hβ.2⟩).ne'

/-- The weighted drift `-(u + x·∇u)/2` in frame components. -/
theorem inner_frame_drift (hs : 0 < s) (hβ : β ∈ Ioo 0 (Real.pi / 2)) (hθ : θ ∈ Ioo 0 Real.pi)
    (φ : ℝ) (U : Fin 3 → TrigPoly2 Mβ Mθ ℝ) (h₁ : Mβ + 2 ≤ Nβ) (h₂ : Mθ ≤ Nθ) (k : Fin 3) :
    Real.sin β / Real.cos β ^ 2 * ⟪frame θ φ k, (-(1 / 2) : ℝ) •
      (field s U (point (s * Real.tan β) θ φ) +
        fderiv ℝ (field s U) (point (s * Real.tan β) θ φ) (point (s * Real.tan β) θ φ))⟫ =
      (drift U k : TrigPoly2 Nβ Nθ ℝ).eval β θ := by
  have hdiff (j : Fin 3) : DifferentiableAt ℝ (fun b ↦ profile U b θ j) β :=
    ((Real.hasDerivAt_cos β).fun_mul (hasDerivAt_eval_β (U j) β θ)).differentiableAt
  have hc := cos_ne_zero_of_mem hβ
  rw [inner_smul_right, inner_add_right, field,
    axisymmetricField_compactifiedProfile_point hs hβ hθ, inner_frame_frameVector,
    fderiv_axisymmetricField_compactifiedProfile_point_self hs hβ hθ
      (contDiff_profile U).contDiffAt, inner_frame_frameVector, Pi.smul_apply, smul_eq_mul,
    deriv_pi hdiff, eval_drift U β θ h₁ h₂ k]
  simp only [profile, deriv_cos_mul_eval_β]
  linear_combination (norm := skip) (Real.sin β * (U k).eval β θ / (2 * Real.cos β)) *
    Real.sin_sq_add_cos_sq β
  field_simp
  ring

/-- The weighted convection `(a·∇)u` in frame components, `A` the tables of `a`. -/
theorem inner_frame_convection (hs : 0 < s) (hβ : β ∈ Ioo 0 (Real.pi / 2))
    (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) {A : Fin 3 → TrigPoly2 Kβ Kθ ℝ}
    {U : Fin 3 → TrigPoly2 Mβ Mθ ℝ} (hA : ∀ i k l, (A 2).coeff i 0 k l = 0)
    (hU : ∀ i k l, (U 2).coeff i 0 k l = 0) (h₁ : Kβ + Mβ + 3 ≤ Nβ) (h₂ : Kθ + Mθ + 1 ≤ Nθ)
    (k : Fin 3) :
    Real.sin β / Real.cos β ^ 2 * ⟪frame θ φ k, PDE.advectiveDerivative (field s A) (field s U)
      (point (s * Real.tan β) θ φ)⟫ = (convection s A U k : TrigPoly2 Nβ Nθ ℝ).eval β θ := by
  have hr := mul_tan_pos hs hβ
  have hS := sin_ne_zero_of_mem hβ
  have hc := cos_ne_zero_of_mem hβ
  have hT : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have hs' : s ≠ 0 := hs.ne'
  have hQA := (eval_divSinθ_mul_sin _ hA β θ).symm
  have hQU := (eval_divSinθ_mul_sin _ hU β θ).symm
  rw [inner_frame_eq_frameCoords hr hθ φ, field, field,
    frame_advectiveDerivative_axisymmetricField_axisymmetricField_compactifiedProfile hs hβ hθ
      (contDiff_profile U).contDiffAt]
  fin_cases k
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, profile, deriv_cos_mul_eval_β,
      deriv_const_mul_eval_θ]
    rw [eval_convection_zero s A U β θ h₁ h₂]
    field_simp
    ring
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, profile,
      deriv_cos_mul_eval_β, deriv_const_mul_eval_θ]
    rw [eval_convection_one s A U β θ h₁ h₂, swirlDivSinθ]
    rw [hQU]
    field_simp
    ring
  · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, profile,
      deriv_cos_mul_eval_β, deriv_const_mul_eval_θ]
    rw [eval_convection_two s A U β θ h₁ h₂, swirlDivSinθ]
    rw [hQA]
    field_simp
    ring

/-- The weighted vector Laplacian in frame components. -/
theorem inner_frame_laplacian (hs : 0 < s) (hβ : β ∈ Ioo 0 (Real.pi / 2))
    (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) {U : Fin 3 → TrigPoly2 Mβ Mθ ℝ} (hU : Supported U)
    (h₁ : Mβ + 4 ≤ Nβ) (h₂ : Mθ + 1 ≤ Nθ) (k : Fin 3) :
    Real.sin β / Real.cos β ^ 2 * ⟪frame θ φ k,
      PDE.laplacian (field s U) (point (s * Real.tan β) θ φ)⟫ =
      (radialLaplacian s U k + angularLaplacian s U k : TrigPoly2 Nβ Nθ ℝ).eval β θ := by
  have hr := mul_tan_pos hs hβ
  have hS := sin_ne_zero_of_mem hβ
  have hc := cos_ne_zero_of_mem hβ
  have hT : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have hs' : s ≠ 0 := hs.ne'
  have hV0 := hU.eval_divSinβ_mul_sin 0 β θ
  have hV0θ := eval_dθ_mul_sin_β (hU.eval_divSinβ_mul_sin 0) β θ
  have hV0θθ := eval_dθ_mul_sin_β (eval_dθ_mul_sin_β (hU.eval_divSinβ_mul_sin 0)) β θ
  have hV1 := hU.eval_divSinβ_mul_sin 1 β θ
  have hV1θ := eval_dθ_mul_sin_β (hU.eval_divSinβ_mul_sin 1) β θ
  have hV1θθ := eval_dθ_mul_sin_β (eval_dθ_mul_sin_β (hU.eval_divSinβ_mul_sin 1)) β θ
  have hV2 := hU.eval_divSinβ_mul_sin 2 β θ
  have hV2θ := eval_dθ_mul_sin_β (hU.eval_divSinβ_mul_sin 2) β θ
  have hV2θθ := eval_dθ_mul_sin_β (eval_dθ_mul_sin_β (hU.eval_divSinβ_mul_sin 2)) β θ
  have hZ := hU.eval_radialDθDivSinβθ_mul_sin β θ
  have hZθ := eval_dθ_mul_sin_θ hU.eval_radialDθDivSinβθ_mul_sin β θ
  have hW1 := hU.eval_polarDivSinβθ_mul_sin β θ
  have hW1θ := eval_dθ_mul_sin_θ hU.eval_polarDivSinβθ_mul_sin β θ
  have hW1θθ := eval_dθ_dθ_mul_sin_θ hU.eval_polarDivSinβθ_mul_sin β θ
  have hW2 := hU.eval_swirlDivSinβθ_mul_sin β θ
  have hW2θ := eval_dθ_mul_sin_θ hU.eval_swirlDivSinβθ_mul_sin β θ
  have hW2θθ := eval_dθ_dθ_mul_sin_θ hU.eval_swirlDivSinβθ_mul_sin β θ
  rw [inner_frame_eq_frameCoords hr hθ φ, field,
    frame_laplacian_axisymmetricField_compactifiedProfile hs hβ hθ
      (contDiff_profile U).contDiffAt, eval_add,
    eval_radialLaplacian s U β θ (by omega) (by omega)]
  fin_cases k
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, compactifiedSphericalLaplacian, profile,
      smul_eq_mul, deriv_cos_mul_eval_β, deriv_deriv_cos_mul_eval_β, deriv_const_mul_eval_θ,
      deriv_deriv_const_mul_eval_θ, deriv_sin_mul_const_mul_eval_θ]
    rw [eval_angularLaplacian_zero s U β θ (by omega) h₂]
    simp only [← hV0, ← hV0θ, ← hV0θθ, ← hV1, ← hV1θ, ← hZ, ← hZθ, ← hW1, ← hW1θ]
    field_simp
    ring
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      compactifiedSphericalLaplacian, profile, smul_eq_mul, deriv_cos_mul_eval_β,
      deriv_deriv_cos_mul_eval_β, deriv_const_mul_eval_θ, deriv_deriv_const_mul_eval_θ,
      deriv_sin_mul_const_mul_eval_θ]
    rw [eval_angularLaplacian_one s U β θ (by omega) h₂]
    simp only [← hV0θ, ← hV1, ← hV1θ, ← hV1θθ, ← hZ, ← hW1, ← hW1θ, ← hW1θθ]
    field_simp
    linear_combination (polarDivSinβθ U).eval β θ * Real.sin_sq_add_cos_sq θ
  · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      compactifiedSphericalLaplacian, profile, smul_eq_mul, deriv_cos_mul_eval_β,
      deriv_deriv_cos_mul_eval_β, deriv_const_mul_eval_θ, deriv_deriv_const_mul_eval_θ,
      deriv_sin_mul_const_mul_eval_θ]
    rw [eval_angularLaplacian_two s U β θ (by omega) h₂]
    simp only [← hV2, ← hV2θ, ← hV2θθ, ← hW2, ← hW2θ, ← hW2θθ]
    field_simp
    linear_combination (swirlDivSinβθ U).eval β θ * Real.sin_sq_add_cos_sq θ

/-- The weighted gradient of the pressure in frame components. -/
theorem inner_frame_pressureGradient (hs : 0 < s) (hβ : β ∈ Ioo 0 (Real.pi / 2))
    (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) (P : TrigPoly2 Mβ Mθ ℝ) (h₁ : Mβ + 2 ≤ Nβ)
    (h₂ : Mθ ≤ Nθ) (k : Fin 3) :
    Real.sin β / Real.cos β ^ 2 * ⟪frame θ φ k,
      _root_.gradient (pressureField s P) (point (s * Real.tan β) θ φ)⟫ =
      (pressureGradient s P k : TrigPoly2 Nβ Nθ ℝ).eval β θ := by
  have hr := mul_tan_pos hs hβ
  have hS := sin_ne_zero_of_mem hβ
  have hc := cos_ne_zero_of_mem hβ
  have hs' : s ≠ 0 := hs.ne'
  rw [inner_frame_eq_frameCoords hr hθ φ, pressureField,
    frame_gradient_axisymmetricFunction_compactifiedProfile hs hβ hθ
      (contDiff_pressureProfile P).contDiffAt]
  fin_cases k
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, pressureProfile, deriv_cos_mul_eval_β]
    rw [eval_pressureGradient_zero s P β θ h₁ h₂]
    field_simp
    ring
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, pressureProfile,
      deriv_const_mul_eval_θ]
    rw [eval_pressureGradient_one s P β θ h₂ (by omega)]
    field_simp
  · simp [eval_pressureGradient_two]

/-- The weighted stationary residual `-(u + x·∇u)/2 + (u·∇)u - Δu - ∇p` in frame
components. -/
theorem inner_frame_residual (hs : 0 < s) (hβ : β ∈ Ioo 0 (Real.pi / 2))
    (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) {U : Fin 3 → TrigPoly2 Mβ Mθ ℝ} (hU : Supported U)
    (P : TrigPoly2 Mβ Mθ ℝ) (h₁ : 2 * Mβ + 4 ≤ Nβ) (h₂ : 2 * Mθ + 1 ≤ Nθ) (k : Fin 3) :
    Real.sin β / Real.cos β ^ 2 * ⟪frame θ φ k, (-(1 / 2) : ℝ) •
      (field s U (point (s * Real.tan β) θ φ) +
        fderiv ℝ (field s U) (point (s * Real.tan β) θ φ) (point (s * Real.tan β) θ φ)) +
      PDE.advectiveDerivative (field s U) (field s U) (point (s * Real.tan β) θ φ) -
      PDE.laplacian (field s U) (point (s * Real.tan β) θ φ) -
      _root_.gradient (pressureField s P) (point (s * Real.tan β) θ φ)⟫ =
      (residual s U P k : TrigPoly2 Nβ Nθ ℝ).eval β θ := by
  rw [inner_sub_right, inner_sub_right, inner_add_right, mul_sub, mul_sub, mul_add,
    inner_frame_drift (Nβ := Nβ) (Nθ := Nθ) hs hβ hθ φ U (by omega) (by omega),
    inner_frame_convection (Nβ := Nβ) (Nθ := Nθ) hs hβ hθ φ hU.swirl_coeff_cos_θ
      hU.swirl_coeff_cos_θ (by omega) (by omega),
    inner_frame_laplacian (Nβ := Nβ) (Nθ := Nθ) hs hβ hθ φ hU (by omega) (by omega),
    inner_frame_pressureGradient (Nβ := Nβ) (Nθ := Nθ) hs hβ hθ φ P (by omega) (by omega)]
  simp only [residual, eval_add, eval_sub]
  ring

/-- The frame matrix of the derivative of the field is the gradient table. -/
theorem inner_frame_fderiv_field (hs : 0 < s) (hβ : β ∈ Ioo 0 (Real.pi / 2))
    (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) {U : Fin 3 → TrigPoly2 Mβ Mθ ℝ} (hU : Supported U)
    (h₁ : Mβ + 3 ≤ Nβ) (h₂ : Mθ + 1 ≤ Nθ) (i j : Fin 3) :
    ⟪frame θ φ i, fderiv ℝ (field s U) (point (s * Real.tan β) θ φ) (frame θ φ j)⟫ =
      (gradient s U i j : TrigPoly2 Nβ Nθ ℝ).eval β θ := by
  have hS := sin_ne_zero_of_mem hβ
  have hc := cos_ne_zero_of_mem hβ
  have hT : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have hs' : s ≠ 0 := hs.ne'
  have hV0 := hU.eval_divSinβ_mul_sin 0 β θ
  have hV0θ := eval_dθ_mul_sin_β (hU.eval_divSinβ_mul_sin 0) β θ
  have hV1 := hU.eval_divSinβ_mul_sin 1 β θ
  have hV1θ := eval_dθ_mul_sin_β (hU.eval_divSinβ_mul_sin 1) β θ
  have hV2 := hU.eval_divSinβ_mul_sin 2 β θ
  have hV2θ := eval_dθ_mul_sin_β (hU.eval_divSinβ_mul_sin 2) β θ
  have hW1 := hU.eval_polarDivSinβθ_mul_sin β θ
  have hW2 := hU.eval_swirlDivSinβθ_mul_sin β θ
  rw [field, frame_fderiv_axisymmetricField_compactifiedProfile hs hβ hθ
    (contDiff_profile U).contDiffAt i j]
  fin_cases i <;> fin_cases j <;>
    simp only [compactifiedGradientMatrix, gradient, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, profile, deriv_cos_mul_eval_β,
      deriv_const_mul_eval_θ] <;>
    simp (disch := omega) only [eval_smul, eval_add, eval_sub, eval_resize, eval_mul,
      eval_sinβ, eval_cosβ, eval_cosθ, Algebra.algebraMap_self, RingHom.id_apply] <;>
    simp only [← hV0, ← hV0θ, ← hV1, ← hV1θ, ← hV2, ← hV2θ, ← hW1, ← hW2] <;>
    field_simp <;>
    ring

end NavierStokes.SpectralProfile.CompactifiedTrig
