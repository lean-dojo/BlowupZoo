/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.Angles
public import AffineCore.Framework.ODE.Along

/-!
# The wedge of two consecutive covectors

For two consecutive layers `i` and `j = i + 1` the quantity `‖ζ_j‖ sin(tilt_j - tilt_i) ‖ζ_i‖` is
the determinant `det(ζ_j, ζ_i)` of their covectors (`norm_mul_sin_sub_mul_norm`), and it is
conserved along every solution of the stage field (`kappa_mul_norm_const`). At a planting, where
`ζ_i` is vertical and `ζ_j = unitAt s`, it equals `sin s ‖ζ_i‖` (`wedge_at_planting`), so
`wedge_eq_planting_of_solvesOn` keeps this value along the whole run.
-/

public section

noncomputable section

open Set BoussinesqBlowup BoussinesqBlowup.Tower

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace WedgePlanting

open Readings

/-- With a positive vertical component, `cos(tilt_i) = (ζ_i)_1 / ‖ζ_i‖`. -/
theorem cos_tilt_eq {m : ℕ} (P : Planting m) (x : StageState m) (i : Fin m)
    (h2 : 0 < zeta P x i 1) :
    Real.cos (Real.arcsin (ehat P x i 0)) = zeta P x i 1 / ‖zeta P x i‖ := by
  set z := zeta P x i
  have hn : 0 < ‖z‖ := by
    have h := normSq_coord z
    have : 0 < ‖z‖ ^ 2 := by rw [h]; positivity
    exact lt_of_le_of_ne (norm_nonneg _) (fun h0 ↦ by rw [← h0] at this; simp at this)
  have he0 : ehat P x i 0 = z 0 / ‖z‖ := by
    unfold ehat Mat2.unitVec
    rw [PiLp.smul_apply, smul_eq_mul]
    ring
  rw [Real.cos_arcsin, he0]
  have hsq : 1 - (z 0 / ‖z‖) ^ 2 = (z 1 / ‖z‖) ^ 2 := by
    have h := normSq_coord z
    field_simp
    linarith
  rw [hsq, Real.sqrt_sq (div_nonneg h2.le hn.le)]

/-- `sin(tilt_i) = (ζ_i)_0 / ‖ζ_i‖`. -/
theorem sin_tilt_eq {m : ℕ} (P : Planting m) (x : StageState m) (i : Fin m) :
    Real.sin (Real.arcsin (ehat P x i 0)) = zeta P x i 0 / ‖zeta P x i‖ := by
  have hb := abs_le.1 (Angles.abs_ehat_one_le_one P x i)
  rw [Real.sin_arcsin hb.1 hb.2]
  unfold ehat Mat2.unitVec
  rw [PiLp.smul_apply, smul_eq_mul]
  ring

/-- With positive vertical components, `‖ζ_j‖ sin(tilt_j - tilt_i) ‖ζ_i‖ = det(ζ_j, ζ_i)`. -/
private theorem norm_mul_sin_sub_mul_norm {m : ℕ} (P : Planting m) (x : StageState m) (i j : Fin m)
    (hi2 : 0 < zeta P x i 1) (hj2 : 0 < zeta P x j 1) :
    ‖zeta P x j‖ * Real.sin (Real.arcsin (ehat P x j 0) - Real.arcsin (ehat P x i 0)) *
        ‖zeta P x i‖ = det2 (zeta P x j) (zeta P x i) := by
  have hni : zeta P x i ≠ 0 := fun h ↦ by rw [h] at hi2; simp at hi2
  have hnj : zeta P x j ≠ 0 := fun h ↦ by rw [h] at hj2; simp at hj2
  have hni' : ‖zeta P x i‖ ≠ 0 := norm_ne_zero_iff.2 hni
  have hnj' : ‖zeta P x j‖ ≠ 0 := norm_ne_zero_iff.2 hnj
  rw [Real.sin_sub, sin_tilt_eq P x j, sin_tilt_eq P x i, cos_tilt_eq P x i hi2,
    cos_tilt_eq P x j hj2]
  unfold det2
  field_simp

/-- Along a solution with invertible flow maps and positive vertical components for the consecutive
layers `i` and `i + 1`, the wedge `‖ζ_j‖ sin(tilt_j - tilt_i) ‖ζ_i‖` is constant on `[a, b]`. -/
theorem kappa_mul_norm_const {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (i j : Fin m)
    (hij : j.val = i.val + 1)
    (hdeti : ∀ s ∈ Icc a b, Mat2.det ((x s).M i) ≠ 0)
    (hdetj : ∀ s ∈ Icc a b, Mat2.det ((x s).M j) ≠ 0)
    (hi2 : ∀ s ∈ Icc a b, 0 < zeta P (x s) i 1) (hj2 : ∀ s ∈ Icc a b, 0 < zeta P (x s) j 1) :
    ∀ s ∈ Icc a b,
      ‖zeta P (x s) j‖ *
          Real.sin (Real.arcsin (ehat P (x s) j 0) - Real.arcsin (ehat P (x s) i 0)) *
          ‖zeta P (x s) i‖ =
        ‖zeta P (x a) j‖ *
          Real.sin (Real.arcsin (ehat P (x a) j 0) - Real.arcsin (ehat P (x a) i 0)) *
          ‖zeta P (x a) i‖ := by
  intro s hs
  have ha : a ∈ Icc a b := ⟨le_rfl, hs.1.trans hs.2⟩
  rw [norm_mul_sin_sub_mul_norm P (x s) i j (hi2 s hs) (hj2 s hs),
    norm_mul_sin_sub_mul_norm P (x a) i j (hi2 a ha) (hj2 a ha)]
  have hw := Along.wedge_consecutive_const hx i j hij hdeti hdetj s hs
  have hanti : ∀ v w : R2, det2 v w = -det2 w v := fun v w ↦ by unfold det2; ring
  rw [hanti, hw, ← hanti]

/-- If `ζ_i` is vertical with positive second coordinate and `ζ_j = unitAt s`, then
`det(ζ_j, ζ_i) = sin s ‖ζ_i‖`. -/
private theorem wedge_at_planting {m : ℕ} (P : Planting m) (x : StageState m) (i j : Fin m) {s : ℝ}
    (hz1 : zeta P x i 0 = 0) (hz2 : 0 < zeta P x i 1) (hζj : zeta P x j = Mat2.unitAt s) :
    det2 (zeta P x j) (zeta P x i) = Real.sin s * ‖zeta P x i‖ := by
  have hnorm : ‖zeta P x i‖ = zeta P x i 1 := by
    have h := normSq_coord (zeta P x i)
    rw [hz1] at h
    have h' : ‖zeta P x i‖ ^ 2 = (zeta P x i 1) ^ 2 := by rw [h]; ring
    exact (pow_left_inj₀ (norm_nonneg _) hz2.le two_ne_zero).1 h'
  obtain ⟨h0, h1⟩ := Mat2.unitAt_coord s
  unfold det2
  rw [hζj, h0, h1, hz1, hnorm]
  ring

/-- Along a solution started at a planting, with `ζ_i` vertical and `ζ_j = unitAt s` at the start,
the wedge equals `sin s ‖ζ_i(a)‖` on all of `[a, b]`. -/
theorem wedge_eq_planting_of_solvesOn {m : ℕ} {eta : ℝ → ℝ} {P : Planting m}
    {u : ℝ → StageState m → ℝ} {U : Set (StageState m)} {a b s : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (i j : Fin m)
    (hij : j.val = i.val + 1)
    (hdeti : ∀ t ∈ Icc a b, Mat2.det ((x t).M i) ≠ 0)
    (hdetj : ∀ t ∈ Icc a b, Mat2.det ((x t).M j) ≠ 0)
    (hi2 : ∀ t ∈ Icc a b, 0 < zeta P (x t) i 1) (hj2 : ∀ t ∈ Icc a b, 0 < zeta P (x t) j 1)
    (hz1 : zeta P (x a) i 0 = 0) (hζj : zeta P (x a) j = Mat2.unitAt s) :
    ∀ t ∈ Icc a b,
      ‖zeta P (x t) j‖ *
          Real.sin (Real.arcsin (ehat P (x t) j 0) - Real.arcsin (ehat P (x t) i 0)) *
          ‖zeta P (x t) i‖ = Real.sin s * ‖zeta P (x a) i‖ := by
  intro t ht
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  rw [kappa_mul_norm_const hx i j hij hdeti hdetj hi2 hj2 t ht,
    norm_mul_sin_sub_mul_norm P (x a) i j (hi2 a ha) (hj2 a ha)]
  exact wedge_at_planting P (x a) i j hz1 (hi2 a ha) hζj

end WedgePlanting
end StageAux
end Skeleton
end AffineCore
