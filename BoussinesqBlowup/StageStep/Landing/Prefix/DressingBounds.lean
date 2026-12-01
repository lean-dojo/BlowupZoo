/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import BoussinesqBlowup.Kit.SmoothODE
import BoussinesqBlowup.Layer.Propagator
import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates

public import BoussinesqBlowup.StageStep.Landing.Prefix.LeverTilt

/-!
# The readings and the dressing bounds of the prefix

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `reduced_dressed_prefix_aux_smooth_C1`: A function with a continuous derivative within `[a, b]` is
  `C^1` there.
* `reduced_dressed_prefix_aux_torque`: The torque of the reduced equation, evaluated at the parent's
  tilt and the child tilt and multiplied by the cross component, is the first coordinate of the
  child's wave vector.
* `reduced_dressed_prefix_aux_eps23_pp`: The perpendicular preserves inner products.
* `reduced_dressed_prefix_aux_eps23_entry`: An entry `⟨x, M y⟩` between unit vectors is at most
  `‖M‖`.
* `reduced_dressed_prefix_aux_eps23_P`: The shear `v ⊗ v^⊥` applied to `x` is `⟨v, x⟩ v^⊥`.
* `reduced_dressed_prefix_aux_eps23_frame`: The orthonormal frame `w`, `w^⊥` of a nonzero vector
  after normalisation.
* `reduced_dressed_prefix_aux_eps23_scale`: Entries of a matrix in the frame of `w` scale with
  `‖w‖^2` against the unit frame.
* `reduced_dressed_prefix_aux_eps23_alg`: The algebraic identity that splits the child's coefficient
  rate into the strain difference of the two backgrounds and the parent's own strain.
* `reduced_dressed_prefix_aux_eps23_feedDen`: The feed denominator at the child tilt `C = ψ0 ⟨ξ, u⟩
  / ⟨ξ^⊥, u⟩` is `ψ0^2 ‖ξ‖^2 / ⟨ξ^⊥, u⟩^2`.
* `reduced_dressed_prefix_aux_sweep_c`: The derivative of the ratio `⟨ξ, w⟩ / ⟨ξ^⊥, w⟩` of two
  covectors transported by `-A₁ᵀ` and `-A₀ᵀ`.
* `reduced_dressed_prefix_aux_sweep_alg`: The algebraic form of that derivative used to split it
  into the reduced right side and the dressing terms.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace BoussinesqBlowup
namespace Tower
open Layer ReducedSystem

/-- A function with a continuous derivative within `[a, b]` is `C^1` there. -/
theorem reduced_dressed_prefix_aux_smooth_C1 {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {a b : ℝ}
    (hab : a < b) {f : ℝ → F} {f' : ℝ → F}
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t) (hc : ContinuousOn f' (Icc a b)) :
    ContDiffOn ℝ 1 f (Icc a b) := by
  have hU := uniqueDiffOn_Icc hab
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_derivWithin hU]
  refine ⟨fun t ht ↦ (hd t ht).differentiableWithinAt, fun h ↦ absurd h (by simp), ?_⟩
  rw [contDiffOn_zero]
  exact hc.congr fun t ht ↦ (hd t ht).derivWithin (hU t ht)

/-- The torque of the reduced equation, evaluated at the parent's tilt and the child tilt and
multiplied by the cross component, is the first coordinate of the child's wave vector. -/
theorem reduced_dressed_prefix_aux_torque (ψ₀ : ℝ) (hψ : ψ₀ ≠ 0) (v w : R2) (hw : w ≠ 0)
    (hφ : -(Real.pi / 2) < Complex.arg ⟨w 0, w 1⟩)
    (hD : inner ℝ (perp v) ((‖w‖)⁻¹ • w) ≠ 0) :
    torque ψ₀ (Complex.arg (⟨w 0, w 1⟩ * (starRingEnd ℂ) Complex.I) / ψ₀)
        (ψ₀ * inner ℝ v ((‖w‖)⁻¹ • w) / inner ℝ (perp v) ((‖w‖)⁻¹ • w)) *
      inner ℝ (perp v) ((‖w‖)⁻¹ • w) = v 0 := by
  obtain ⟨hw0, hw1, htilt⟩ := TowerEstimates.tilt_geometry w hw
  set φ := Complex.arg ⟨w 0, w 1⟩
  set τ := Complex.arg (⟨w 0, w 1⟩ * (starRingEnd ℂ) Complex.I) with hτdef
  have hτ : τ = φ - Real.pi / 2 := htilt hφ
  have hφ' : φ = τ + Real.pi / 2 := by linarith
  have hcos : Real.cos φ = -Real.sin τ := by rw [hφ', Real.cos_add_pi_div_two]
  have hsin : Real.sin φ = Real.cos τ := by rw [hφ', Real.sin_add_pi_div_two]
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have hu0 : ((‖w‖)⁻¹ • w) 0 = -Real.sin τ := by
    rw [PiLp.smul_apply, smul_eq_mul, hw0, hcos]; field_simp
  have hu1 : ((‖w‖)⁻¹ • w) 1 = Real.cos τ := by
    rw [PiLp.smul_apply, smul_eq_mul, hw1, hsin]; field_simp
  have hin : inner ℝ v ((‖w‖)⁻¹ • w) = -(v 0 * Real.sin τ) + v 1 * Real.cos τ := by
    rw [BoussinesqBlowup.inner_coord, hu0, hu1]; ring
  have hDn : inner ℝ (perp v) ((‖w‖)⁻¹ • w) = v 1 * Real.sin τ + v 0 * Real.cos τ := by
    rw [BoussinesqBlowup.inner_coord, (Tower.frame2D_facts_aux_perp_coord v).1,
      (Tower.frame2D_facts_aux_perp_coord v).2, hu0, hu1]; ring
  rw [hin, hDn]
  rw [hDn] at hD
  set cN : ℝ := -(v 0 * Real.sin τ) + v 1 * Real.cos τ with hcN
  set Dn : ℝ := v 1 * Real.sin τ + v 0 * Real.cos τ with hDn'
  unfold torque
  have hc : ψ₀ * (τ / ψ₀) = τ := by field_simp
  rw [hc]
  have key : (Real.cos τ - ψ₀ * cN / Dn * Real.sin τ / ψ₀) * Dn =
      Dn * Real.cos τ - cN * Real.sin τ := by
    grind
  rw [key, hcN, hDn']
  linear_combination (v 0) * Real.sin_sq_add_cos_sq τ

/-- The perpendicular preserves inner products. -/
theorem reduced_dressed_prefix_aux_eps23_pp (a b : R2) : inner ℝ (perp a) (perp b) =
    inner ℝ a b := by
  rw [BoussinesqBlowup.inner_coord, BoussinesqBlowup.inner_coord,
      (Tower.frame2D_facts_aux_perp_coord a).1,
    (Tower.frame2D_facts_aux_perp_coord a).2, (Tower.frame2D_facts_aux_perp_coord b).1,
      (Tower.frame2D_facts_aux_perp_coord b).2]
  ring

/-- An entry `⟨x, M y⟩` between unit vectors is at most `‖M‖`. -/
theorem reduced_dressed_prefix_aux_eps23_entry (M : R2 →L[ℝ] R2) (x y : R2) (hx : ‖x‖ = 1)
    (hy : ‖y‖ = 1) :
    |inner ℝ x (M y)| ≤ ‖M‖ := by
  calc |inner ℝ x (M y)| ≤ ‖x‖ * ‖M y‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖M‖ * ‖y‖) := by gcongr; exact M.le_opNorm y
    _ = ‖M‖ := by rw [hx, hy]; ring

/-- The shear `v ⊗ v^⊥` applied to `x` is `⟨v, x⟩ v^⊥`. -/
theorem reduced_dressed_prefix_aux_eps23_P (v x : R2) :
    (ContinuousLinearMap.smulRight (innerSL ℝ v) (perp v)) x = inner ℝ v x • perp v := by rfl

/-- The orthonormal frame `w`, `w^⊥` of a nonzero vector after normalisation. -/
theorem reduced_dressed_prefix_aux_eps23_frame (w : R2) (hw : w ≠ 0) :
    w = ‖w‖ • unitVec w ∧ ‖unitVec w‖ = 1 ∧ inner ℝ (unitVec w) (unitVec w) = 1 ∧
    inner ℝ (perp (unitVec w)) (perp (unitVec w)) = 1 ∧ inner ℝ (unitVec w) (perp (unitVec w)) = 0 ∧
    inner ℝ (perp (unitVec w)) (unitVec w) = 0 ∧ ‖perp (unitVec w)‖ = 1 := by
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have h1 : ‖unitVec w‖ = 1 := Tower.frame2D_facts_aux_unit_norm w hw
  refine ⟨?_, h1, ?_, ?_, Tower.frame2D_facts_aux_inner_self_perp _, ?_, ?_⟩
  · unfold unitVec; rw [smul_smul, one_div, mul_inv_cancel₀ hn, one_smul]
  · rw [real_inner_self_eq_norm_sq, h1]; norm_num
  · rw [reduced_dressed_prefix_aux_eps23_pp, real_inner_self_eq_norm_sq, h1]; norm_num
  · rw [real_inner_comm]; exact Tower.frame2D_facts_aux_inner_self_perp _
  · rw [Tower.frame2D_facts_aux_norm_perp, h1]

/-- Entries of a matrix in the frame of `w` scale with `‖w‖^2` against the unit frame. -/
theorem reduced_dressed_prefix_aux_eps23_scale (M : R2 →L[ℝ] R2) (w : R2) (hw : w ≠ 0) :
    inner ℝ w (M w) = ‖w‖ ^ 2 * inner ℝ (unitVec w) (M (unitVec w)) ∧
    inner ℝ (perp w) (M (perp w)) = ‖w‖ ^ 2 * inner ℝ (perp (unitVec w)) (M (perp (unitVec w))) ∧
    inner ℝ w (M (perp w)) = ‖w‖ ^ 2 * inner ℝ (unitVec w) (M (perp (unitVec w))) ∧
    inner ℝ (perp w) (M w) = ‖w‖ ^ 2 * inner ℝ (perp (unitVec w)) (M (unitVec w)) := by
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  unfold unitVec
  simp only [Tower.frame2D_facts_aux_perp_smul, map_smul, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp

/-- The algebraic identity that splits the child's coefficient rate into the strain difference of
the two backgrounds and the parent's own strain. -/
theorem reduced_dressed_prefix_aux_eps23_alg (ξ w : R2) (A₀ A₁ : R2 →L[ℝ] R2)
    (hD : inner ℝ (perp ξ) w ≠ 0) :
    (inner ℝ ξ (A₁ (perp w)) - inner ℝ (A₀ (perp ξ)) w) / inner ℝ (perp ξ) w +
      inner ℝ (A₀ w) w / ‖w‖ ^ 2 =
      (inner ℝ ξ w * inner ℝ w ((A₁ - A₀) (perp w)) - inner ℝ (perp ξ) w *
        inner ℝ (perp w) ((A₁ - A₀) (perp w))
        - inner ℝ (perp ξ) w * inner ℝ (perp w) (A₀ (perp w))) /
          (inner ℝ (perp ξ) w * ‖w‖ ^ 2) := by
  have hw : w ≠ 0 := by aesop
  have hw2 : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := BoussinesqBlowup.normSq_coord w
  have hR : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hw)
  rw [div_add_div _ _ hD hR, div_eq_div_iff (mul_ne_zero hD hR) (mul_ne_zero hD hR)]
  have hp : ∀ v : R2, perp v 0 = -(v 1) ∧ perp v 1 = v 0 := Tower.frame2D_facts_aux_perp_coord
  have cA : ∀ (M : R2 →L[ℝ] R2) (v : R2) (i : Fin 2), M v i = v 0 * M (e 0) i + v 1 * M (e 1) i :=
    clm_apply_eq_coord
  simp only [BoussinesqBlowup.inner_coord, sub_apply, PiLp.sub_apply, hw2]
  simp only [cA A₀ w, cA A₀ (perp ξ), cA A₀ (perp w), cA A₁ (perp w), (hp _).1, (hp _).2]
  ring

/-- The feed denominator at the child tilt `C = ψ0 ⟨ξ, u⟩ / ⟨ξ^⊥, u⟩` is `ψ0^2 ‖ξ‖^2 / ⟨ξ^⊥, u⟩^2`.
-/
theorem reduced_dressed_prefix_aux_eps23_feedDen (ψ₀ : ℝ) (ξ u : R2) (hu : ‖u‖ = 1)
    (hD : inner ℝ (perp ξ) u ≠ 0) :
    feedDen ψ₀ (ψ₀ * inner ℝ ξ u / inner ℝ (perp ξ) u) =
      ψ₀ ^ 2 * ‖ξ‖ ^ 2 / inner ℝ (perp ξ) u ^ 2 := by
  have hex := Tower.frame2D_facts_aux_expand u ξ hu
  have hns := Tower.frame2D_facts_aux_normsq_expand u hu (inner ℝ u ξ) (inner ℝ (perp u) ξ)
  rw [← hex] at hns
  have h1 : inner ℝ u ξ = inner ℝ ξ u := real_inner_comm _ _
  have h2 : inner ℝ (perp u) ξ = -inner ℝ (perp ξ) u := by
    rw [inner_perp_left u ξ, real_inner_comm (perp ξ) u]
  rw [h1, h2] at hns
  unfold feedDen
  rw [hns]
  field_simp
  ring

/-- The derivative of the ratio `⟨ξ, w⟩ / ⟨ξ^⊥, w⟩` of two covectors transported by `-A₁ᵀ` and
`-A₀ᵀ`. -/
theorem reduced_dressed_prefix_aux_sweep_c {ξ w : ℝ → R2} {A₀ A₁ : R2 →L[ℝ] R2} {t : ℝ}
    (hξ : HasDerivAt ξ (-(ContinuousLinearMap.adjoint A₁ (ξ t))) t)
    (hw : HasDerivAt w (-(ContinuousLinearMap.adjoint A₀ (w t))) t)
    (hD : inner ℝ (perp (ξ t)) (w t) ≠ 0) :
    HasDerivAt (fun s ↦ inner ℝ (ξ s) (w s) / inner ℝ (perp (ξ s)) (w s))
      (((-(inner ℝ (ξ t) (A₁ (w t))) - inner ℝ (A₀ (ξ t)) (w t)) * inner ℝ (perp (ξ t)) (w t)
        - inner ℝ (ξ t) (w t) * (inner ℝ (ξ t) (A₁ (perp (w t))) - inner ℝ (A₀ (perp (ξ t))) (w t)))
        / (inner ℝ (perp (ξ t)) (w t)) ^ 2) t := by
  have hN := hξ.inner ℝ hw
  have hperp : HasDerivAt (fun s ↦ perp (ξ s)) (perp (-(ContinuousLinearMap.adjoint A₁ (ξ t)))) t :=
    hasDerivWithinAt_univ.1 (Tower.frame2D_facts_aux_perp_hasDerivWithinAt hξ.hasDerivWithinAt)
  have hDd := hperp.inner ℝ hw
  have hc := hN.div hDd hD
  refine hc.congr_deriv ?_
  have hpn : ∀ v : R2, perp (-v) = -perp v := fun v ↦ by
    rw [show -v = (-1 : ℝ) • v by simp, Tower.frame2D_facts_aux_perp_smul]; simp
  have e1 : inner ℝ (ξ t) (-(ContinuousLinearMap.adjoint A₀ (w t))) =
      -inner ℝ (A₀ (ξ t)) (w t) := by
    rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right]
  have e2 : inner ℝ (-(ContinuousLinearMap.adjoint A₁ (ξ t))) (w t) =
      -inner ℝ (ξ t) (A₁ (w t)) := by
    rw [inner_neg_left, ContinuousLinearMap.adjoint_inner_left]
  have e3 : inner ℝ (perp (ξ t)) (-(ContinuousLinearMap.adjoint A₀ (w t))) =
      -inner ℝ (A₀ (perp (ξ t))) (w t) := by
    rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right]
  have e4 : inner ℝ (perp (-(ContinuousLinearMap.adjoint A₁ (ξ t)))) (w t) =
      inner ℝ (ξ t) (A₁ (perp (w t))) := by
    rw [hpn, inner_neg_left, inner_perp_left, neg_neg,
        ContinuousLinearMap.adjoint_inner_left]
  rw [e1, e2, e3, e4]
  ring

/-- The algebraic form of that derivative used to split it into the reduced right side and the
dressing terms. -/
theorem reduced_dressed_prefix_aux_sweep_alg (ξ w : R2) (A₀ A₁ : R2 →L[ℝ] R2)
    (hD : inner ℝ (perp ξ) w ≠ 0) :
    ((-(inner ℝ ξ (A₁ w)) - inner ℝ (A₀ ξ) w) * inner ℝ (perp ξ) w
        - inner ℝ ξ w * (inner ℝ ξ (A₁ (perp w)) - inner ℝ (A₀ (perp ξ)) w)) /
          (inner ℝ (perp ξ) w) ^ 2 =
      (inner ℝ (perp w) ((A₁ - A₀) w) * (inner ℝ (perp ξ) w) ^ 2
        - inner ℝ ξ w * inner ℝ (perp ξ) w *
          (inner ℝ w ((A₁ - A₀) w) - inner ℝ (perp w) ((A₁ - A₀) (perp w)))
        - (inner ℝ ξ w) ^ 2 * inner ℝ w ((A₁ - A₀) (perp w))
        + (inner ℝ w (A₀ (perp w)) + inner ℝ (perp w) (A₀ w)) * (inner ℝ (perp ξ) w) ^ 2
        - inner ℝ ξ w * inner ℝ (perp ξ) w * (inner ℝ w (A₀ w) - inner ℝ (perp w) (A₀ (perp w))))
        / ((inner ℝ (perp ξ) w) ^ 2 * ‖w‖ ^ 2) := by
  have hw : w ≠ 0 := by aesop
  have hw2 : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := BoussinesqBlowup.normSq_coord w
  have hR : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hw)
  rw [div_eq_div_iff (pow_ne_zero 2 hD) (mul_ne_zero (pow_ne_zero 2 hD) hR)]
  have hp : ∀ v : R2, perp v 0 = -(v 1) ∧ perp v 1 = v 0 := Tower.frame2D_facts_aux_perp_coord
  have cA : ∀ (M : R2 →L[ℝ] R2) (v : R2) (i : Fin 2), M v i = v 0 * M (e 0) i + v 1 * M (e 1) i :=
    clm_apply_eq_coord
  simp only [BoussinesqBlowup.inner_coord, sub_apply, PiLp.sub_apply, hw2]
  simp only [cA A₀ ξ, cA A₀ w, cA A₀ (perp ξ), cA A₀ (perp w), cA A₁ w,
      cA A₁ (perp w), (hp _).1, (hp _).2]
  ring

end Tower
end BoussinesqBlowup
