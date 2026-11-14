/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.TwoScale
import AffineCore.Framework.ODE.Along
import CAS.CEGA

/-!
# Lemma 2.4 at level zero: the layer is exactly linear on its core

On the flat core `‖M⁻¹ x‖ < ℓ/2` intersected with the cell `|N ⟪M⁻ᵀ p, x⟫| < s₀`, the envelope bump
is `1`, the profile `F` is the identity and the stream profile `Fr` is `Fr 0 + s²/2`. There the
level zero temperature `V0` is exactly `w Θ N ⟪ζ, x⟫` and the level zero stream function `Psi0` is
the quadratic `flatQuad`, whose velocity is the shear `(w B N² |ζ|² ⟪ζ̂, x⟫) ζ̂^⊥` with constant
gradient and Laplacian `w B N² |ζ|²` (`LevelZeroShearStatement.proof`).
-/

public section

noncomputable section

open Real Set InnerProductSpace Laplacian Filter Topology
open scoped ContDiff
open BoussinesqBlowup

namespace AffineCore.TwoScale

open AffineCore.CascadeClasses (dd dirA natural dperp Js brA)

namespace LevelZeroShearStatement

/-- The quadratic stream function `y ↦ w B (c + (N ⟪ζ, y⟫)² / 2)` that a level zero layer equals on
its core. -/
def flatQuad (w B c N : ℝ) (ζ : R2) : R2 → ℝ :=
  fun y ↦ w * B * (c + (N * inner ℝ ζ y) ^ 2 / 2)

/-- The linear form `y ↦ ⟪ζ, y⟫` has derivative `innerSL ℝ ζ` at every point. -/
private theorem hasFDerivAt_inner (ζ x : R2) :
    HasFDerivAt (fun y : R2 ↦ inner ℝ ζ y) (innerSL ℝ ζ) x :=
  (innerSL ℝ ζ).hasFDerivAt

/-- Derivative of the one-variable quadratic `σ ↦ w B (c + (N σ)² / 2)`, which is `w B N² σ`. -/
private theorem hasDerivAt_profile (w B c N s : ℝ) :
    HasDerivAt (fun σ : ℝ ↦ w * B * (c + (N * σ) ^ 2 / 2)) (w * B * (N ^ 2 * s)) s := by cas

/-- The derivative of `flatQuad` at `y` is `w B N² ⟪ζ, y⟫` times the form `⟪ζ, ·⟫`. -/
private theorem hasFDerivAt_flatQuad (w B c N : ℝ) (ζ y : R2) :
    HasFDerivAt (flatQuad w B c N ζ) ((w * B * (N ^ 2 * inner ℝ ζ y)) • innerSL ℝ ζ) y :=
  (hasDerivAt_profile w B c N (inner ℝ ζ y)).comp_hasFDerivAt y (hasFDerivAt_inner ζ y)

/-- `flatQuad` is smooth of every order. -/
private theorem contDiff_flatQuad (n : WithTop ℕ∞) (w B c N : ℝ) (ζ : R2) :
    ContDiff ℝ n (flatQuad w B c N ζ) := by
  unfold flatQuad
  exact contDiff_const.mul (contDiff_const.add
    (((contDiff_const.mul (innerSL ℝ ζ).contDiff).pow 2).div_const 2))

/-- The partial derivative `∂_i flatQuad` is the linear function `y ↦ w B N² ζ_i ⟪ζ, y⟫`. -/
private theorem pd_flatQuad (w B c N : ℝ) (ζ : R2) (i : Fin 2) :
    pd i (flatQuad w B c N ζ) = fun y ↦ (w * B * N ^ 2 * ζ i) * inner ℝ ζ y := by
  funext y
  rw [pd, (hasFDerivAt_flatQuad w B c N ζ y).fderiv]
  simp [e, EuclideanSpace.inner_single_right]
  ring

/-- The partial derivative `∂_i` of `y ↦ ⟪ζ, y⟫` is the constant `ζ_i`. -/
private theorem pd_inner (ζ : R2) (i : Fin 2) : pd i (fun y : R2 ↦ inner ℝ ζ y) = fun _ ↦ ζ i := by
  funext y
  rw [pd, (hasFDerivAt_inner ζ y).fderiv]
  simp [e, EuclideanSpace.inner_single_right]

/-- The linear form `y ↦ ⟪ζ, y⟫` is differentiable. -/
private theorem differentiable_inner (ζ : R2) : Differentiable ℝ (fun y : R2 ↦ inner ℝ ζ y) :=
  fun y ↦ (hasFDerivAt_inner ζ y).differentiableAt

/-- A partial derivative commutes with multiplication by a constant, for a differentiable function.
-/
private theorem pd_const_mul (a : ℝ) (g : R2 → ℝ) (i : Fin 2) (hg : Differentiable ℝ g) :
    pd i (fun y ↦ a * g y) = fun y ↦ a * pd i g y := by
  funext x
  unfold pd
  rw [fderiv_const_mul (hg x)]
  rfl

/-- The second partial derivative `∂_i ∂_i flatQuad` is the constant `w B N² ζ_i²`. -/
private theorem pd_pd_flatQuad (w B c N : ℝ) (ζ : R2) (i : Fin 2) (x : R2) :
    pd i (pd i (flatQuad w B c N ζ)) x = w * B * N ^ 2 * ζ i * ζ i := by
  rw [pd_flatQuad, pd_const_mul _ _ i (differentiable_inner ζ), pd_inner]

/-- The Laplacian of `flatQuad` is the constant `w B N² |ζ|²`. -/
private theorem laplacian_flatQuad (w B c N : ℝ) (ζ x : R2) :
    Δ (flatQuad w B c N ζ) x = w * (B * N ^ 2 * ‖ζ‖ ^ 2) := by
  rw [biotSavart_curl_aux (flatQuad w B c N ζ) (contDiff_flatQuad ∞ w B c N ζ) x,
    pd_pd_flatQuad, pd_pd_flatQuad, normSq_coord ζ]
  ring

/-- The linear velocity field `y ↦ w B N² ⟪ζ, y⟫ ζ^⊥` of the quadratic stream function. -/
def rotLin (w B N : ℝ) (ζ : R2) : R2 →L[ℝ] R2 :=
  (w * B * N ^ 2) • (innerSL ℝ ζ).smulRight (Mat2.perp ζ)

/-- Evaluation formula for `rotLin`. -/
private theorem rotLin_apply (w B N : ℝ) (ζ y : R2) :
    rotLin w B N ζ y = (w * B * (N ^ 2 * inner ℝ ζ y)) • Mat2.perp ζ := by
  simp only [rotLin, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul]
  congr 1
  ring

/-- The rotated gradient of `flatQuad` is the linear shear `rotLin w B N ζ`. -/
private theorem perpGrad_flatQuad (w B c N : ℝ) (ζ : R2) :
    perpGrad (flatQuad w B c N ζ) = fun y ↦ rotLin w B N ζ y := by
  funext y
  rw [rotLin_apply]
  unfold perpGrad
  rw [pd_flatQuad, pd_flatQuad]
  unfold Mat2.perp
  rw [smul_add, smul_smul, smul_smul]
  congr 1
  · congr 1
    ring
  · congr 1
    ring

/-- For `ζ ≠ 0` the shear `w B N² ⟪ζ, y⟫ ζ^⊥` rewritten with the unit vector `ζ̂ = ζ / |ζ|`, as
`(w B N² |ζ|² ⟪ζ̂, y⟫) ζ̂^⊥`. -/
private theorem normalise (w B N : ℝ) (ζ y : R2) (hζ : ζ ≠ 0) :
    (w * B * (N ^ 2 * inner ℝ ζ y)) • Mat2.perp ζ
      = (w * (B * N ^ 2 * ‖ζ‖ ^ 2) * inner ℝ (‖ζ‖⁻¹ • ζ) y) • Mat2.perp (‖ζ‖⁻¹ • ζ) := by
  have hn : ‖ζ‖ ≠ 0 := norm_ne_zero_iff.mpr hζ
  rw [real_inner_smul_left, Mat2.perp_smul, smul_smul]
  congr 1
  field_simp

/-- The intersection of the flat core `‖M⁻¹ y‖ < ℓ/2` with the cell `|N ⟪ζ, y⟫| < s₀` is open. -/
private theorem isOpen_flatCoreCell (Minv : Mat2) (N ℓ s₀ : ℝ) (ζ : R2) :
    IsOpen {y : R2 | ‖Minv y‖ < ℓ / 2 ∧ |N * inner ℝ ζ y| < s₀} := by
  apply IsOpen.inter
  · exact isOpen_lt (continuous_norm.comp Minv.continuous) continuous_const
  · exact isOpen_lt (continuous_abs.comp (continuous_const.mul (innerSL ℝ ζ).continuous))
      continuous_const

/-- On the flat core the rescaled envelope variable `ℓ⁻¹ M⁻¹ y` has norm below `1/2`, where the bump
equals `1`. -/
private theorem scaled_lt_half (Minv : Mat2) (ℓ : ℝ) (hℓ : 0 < ℓ) (y : R2) (hy : ‖Minv y‖ < ℓ / 2) :
    ‖ℓ⁻¹ • Minv y‖ < 1 / 2 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hℓ)]
  calc ℓ⁻¹ * ‖Minv y‖ < ℓ⁻¹ * (ℓ / 2) := mul_lt_mul_of_pos_left hy (inv_pos.mpr hℓ)
    _ = 1 / 2 := by field_simp

/-- Near a point of the flat core and the cell, the lift of the level zero stream function `Psi0`
coincides with `flatQuad w B (Fr 0) N ζ`, given that `Fr` is `Fr 0 + s²/2` on `|s| ≤ s₀` and the
bump is `1` on `|a| < 1/2`. Every derivative identity of the lemma follows from this local equality.
-/
private theorem natural_Psi0_eventuallyEq (Minv : Mat2) (p : R2) (N w B ℓ s₀ : ℝ) (Fr : ℝ → ℝ)
    (f : R2 → ℝ) (hℓ : 0 < ℓ)
    (hFr : ∀ s : ℝ, |s| ≤ s₀ → Fr s = Fr 0 + s ^ 2 / 2)
    (hf : ∀ a : R2, ‖a‖ < 1 / 2 → f a = 1) (t : ℝ) (x : R2)
    (hx : ‖Minv x‖ < ℓ / 2) (hxs : |N * inner ℝ (covec Minv p) x| < s₀) :
    (fun y ↦ natural N (fun _ ↦ covec Minv p) (fun _ ↦ Minv) (Psi0 w B ℓ Fr f) (t, y))
      =ᶠ[𝓝 x] flatQuad w B (Fr 0) N (covec Minv p) := by
  apply Filter.eventuallyEq_of_mem
    ((isOpen_flatCoreCell Minv N ℓ s₀ (covec Minv p)).mem_nhds ⟨hx, hxs⟩)
  intro y hy
  obtain ⟨hy1, hy2⟩ := hy
  change w * B * Fr (N * inner ℝ (covec Minv p) y) * f (ℓ⁻¹ • Minv y)
    = w * B * (Fr 0 + (N * inner ℝ (covec Minv p) y) ^ 2 / 2)
  rw [hFr _ hy2.le, hf _ (scaled_lt_half Minv ℓ hℓ y hy1), mul_one]

end LevelZeroShearStatement

open TwoScale.LevelZeroShearStatement in
/-- Lemma 2.4 at level zero. For `M` of determinant one with inverse `M⁻¹`, `ζ = M⁻ᵀ p ≠ 0`, a
profile `F` linear on `|s| ≤ s₀`, a stream profile `Fr` quadratic there and a bump equal to `1` on
`|a| < 1/2`, every point of the flat core and the cell has: the temperature lift equal to
`w Θ N ⟪ζ, x⟫`, the stream lift of class `C^2` with velocity the shear `(w B N² |ζ|² ⟪ζ̂, x⟫) ζ̂^⊥`,
the same constant velocity gradient, and Laplacian `w B N² |ζ|²`. -/
theorem LevelZeroShearStatement.proof : LevelZeroShearStatement := by
  intro M Minv p N w Θ B ℓ s₀ F Fr f _ _ hζ hℓ _ hF hFr hf t x hx hxs
  have hEq := natural_Psi0_eventuallyEq Minv p N w B ℓ s₀ Fr f hℓ hFr hf t x hx hxs
  have hPG : perpGrad (fun y ↦ natural N (fun _ ↦ covec Minv p) (fun _ ↦ Minv)
        (Psi0 w B ℓ Fr f) (t, y))
      =ᶠ[𝓝 x] fun y ↦ rotLin w B N (covec Minv p) y := by
    rw [← perpGrad_flatQuad w B (Fr 0) N (covec Minv p)]
    exact hEq.fderiv.mono fun y hy ↦ by
      unfold perpGrad pd
      rw [hy]
  have hT : HasFDerivAt (fun y ↦ rotLin w B N (covec Minv p) y) (rotLin w B N (covec Minv p)) x :=
    (rotLin w B N (covec Minv p)).hasFDerivAt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change w * Θ * F (N * inner ℝ (covec Minv p) x) * f (ℓ⁻¹ • Minv x) = _
    rw [hF _ hxs.le, hf _ (scaled_lt_half Minv ℓ hℓ x hx)]
    ring
  · exact (contDiff_flatQuad 2 w B (Fr 0) N (covec Minv p)).contDiffAt.congr_of_eventuallyEq hEq
  · exact hT.differentiableAt.congr_of_eventuallyEq hPG
  · rw [hPG.eq_of_nhds, rotLin_apply, normalise w B N (covec Minv p) x hζ]
  · intro y
    rw [hPG.fderiv_eq, hT.fderiv, rotLin_apply, normalise w B N (covec Minv p) y hζ]
  · rw [(laplacian_congr_nhds hEq).eq_of_nhds, laplacian_flatQuad]

end AffineCore.TwoScale
