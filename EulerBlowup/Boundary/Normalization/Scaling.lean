/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Interfaces.Statements
public import EulerBlowup.Boundary.RescaledSystem
import PDE.FDeriv.PartialDeriv.Dilation
import PDE.Representations.Similarity.Calculus

/-!
# Dilations of the stream function of the cell

## Motivation

In the half-plane the Biot-Savart law has no length scale. The elliptic problem of the cell
depends on the scale `C_l` through the radius `r = 1 - C_l y`. How do the stream function of
the cell and its velocity change under a dilation, so that the dynamic rescaling can be applied
to the Euler system near the wall? (step 1 of the Euler outline, the normalized dynamic
rescaling equations; question `bb-euler`)

## The idea

The physical system near the wall is the rescaled system (6.13) at the scale `1`. For
`a, l > 0` with `a l = c` the dilation `x ↦ l x` maps the cell `rescaledDomain c` onto
`rescaledDomain a` and keeps the radius: `radius a (l x) = radius (a l) x`. A stream
function `φ` of the cell at the scale `a` for the vorticity `ω` therefore gives, for an
amplitude `A`, the stream function `A l⁻² φ(l x)` at the scale `c` for `A ω(l x)`, whose
velocity is `(A / l) u(l x)`. From the scale `1`, its strain at the wall point is `A` times the
strain of `φ`. So the dilation changes the scale of the cell and nothing else in the elliptic
problem. The velocity of the interface is the velocity of the rescaled system of
`RescaledSystem.lean`.

## Main results

* `IsRescaledStream.const_mul_comp_smul`: the dilated stream function is a stream function of
  the cell at the scale `c = a l` for the dilated vorticity, for **all** `a, l > 0`, amplitudes
  `A` and cell streams at the scale `a`.
* `rescaledVelocity_const_mul_comp_smul`: the velocity of the dilated stream function is
  `(A / l) u(l x)` (**all** differentiable `φ`, `l ≠ 0`).
* `partialDeriv_rescaledVelocity_const_mul_comp_smul`: the strain at the wall point of the
  stream dilated from the scale `1` is `A` times the strain of `φ` (**all** `c ≠ 0`).
* `mem_rescaledDomain_mul_iff`, `radius_smul`: the dilation maps the cell at the scale `c` onto
  the cell at the scale `a` and keeps the radius (**all** `a, l > 0`).
* `rescaledVelocity_eq_velocity`: `rescaledVelocity` of `Interfaces/Statements.lean` is `velocity`
  of `RescaledSystem.lean` (**all** fields, scales and times).

## Relations

The Laplacian of a dilated function is a lemma of the library on similarity variables.

`Rescaling.lean` uses the dilation for the stream function, the velocity and the strain of the
normalized rescaled solution. `LocalTheory/WallRegularity.lean` uses it to reduce the regularity
at the scale `c` to the scale `1`. `Continuation.lean` and `ParticleField.lean` use
`rescaledVelocity_const_mul_comp_smul`; `Stability/ScaleContinuity.lean`,
`Stability/ProfileStream.lean` and `Velocity/MainSourceDilation.lean` use the dilation for the
profile and its stream function.

## What stays open

Nothing in this module.
-/

@[expose] public noncomputable section

open PDE (partialDeriv_const_mul_comp_smul)

namespace Euler.BoundaryBlowup

open Set Boussinesq Boussinesq.BoundaryBlowup PDE.Common
open PDE (laplacian)

set_option linter.missingDocs true

variable {a l c : ℝ} {ω φ : ℝ^2 → ℝ}

/-- For `a, l > 0` and `a l = c` the dilation by `l` maps the cell at the scale `c` onto the cell
at the scale `a`. -/
theorem mem_rescaledDomain_mul_iff (ha : 0 < a) (hl : 0 < l) (hc : a * l = c) {x : ℝ^2} :
    x ∈ rescaledDomain c ↔ l • x ∈ rescaledDomain a := by
  subst hc
  simp only [rescaledDomain, mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, abs_mul,
    abs_of_pos hl]
  have hal : 0 < a * l := mul_pos ha hl
  rw [lt_div_iff₀ hal, lt_div_iff₀ hal, lt_div_iff₀ ha, lt_div_iff₀ ha]
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨by nlinarith, mul_pos hl h1, by nlinarith⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨by nlinarith, pos_of_mul_pos_right h1 hl.le, by nlinarith⟩

/-- The radius does not see the dilation: `radius a (l x) = radius (a l) x`. -/
theorem radius_smul (a l : ℝ) (x : ℝ^2) : radius a (l • x) = radius (a * l) x := by
  simp only [radius, PiLp.smul_apply, smul_eq_mul]
  ring

/-- **Dilations of the stream function of the cell.** For `a, l > 0` with `a l = c` and an
amplitude `A`, if `φ` is a stream function of the cell at the scale `a` for `ω`, then
`A l⁻² φ(l x)` is a stream function of the cell at the scale `c` for `A ω(l x)`. It lets the
dynamic rescaling act on the elliptic problem of the cylinder: the scale of the cell is
multiplied by `l`. Proof: the Laplacian scales by `l²`, the derivative across the wall by `l`,
and the radius `1 - a (l y)` is the radius `1 - (a l) y`; the boundary values, the oddness and
the period follow from those of `φ`. -/
theorem IsRescaledStream.const_mul_comp_smul (h : IsRescaledStream a ω φ) (A : ℝ) (ha : 0 < a)
    (hl : 0 < l) (hc : a * l = c) :
    IsRescaledStream c (fun x ↦ A * ω (l • x)) (fun x ↦ A / l ^ 2 * φ (l • x)) where
  contDiff := contDiff_const.mul (h.contDiff.comp (contDiff_const_smul l))
  equation := by
    subst hc
    intro x hx
    have hlx := (mem_rescaledDomain_mul_iff ha hl rfl).1 hx
    have he := h.equation _ hlx
    -- The Laplacian of the dilated function is `l²` times the Laplacian at the dilated point.
    have hlap := PDE.Representations.Similarity.laplacian_scaled_profile_ansatz φ
      (fun _ ↦ A / l ^ 2) (fun _ ↦ l) 0 x 0
    simp only [PDE.Representations.Similarity.scaledProfileAnsatz,
      PDE.Representations.Similarity.centeredDilation, sub_zero, smul_eq_mul] at hlap
    have hd : (∂[(1 : Fin 2)] (fun y ↦ A / l ^ 2 * φ (l • y))) x =
        A / l ^ 2 * l * (∂[(1 : Fin 2)] φ) (l • x) :=
      partialDeriv_const_mul_comp_smul 1 (A / l ^ 2) l
        ((h.contDiff.differentiable (by norm_num)) _)
    rw [hlap, hd, ← radius_smul a l x]
    have hr : radius a (l • x) ≠ 0 := by
      have h2 := hlx.2.2
      rw [lt_div_iff₀ ha] at h2
      simp only [radius]
      linarith
    have hl0 : l ≠ 0 := hl.ne'
    calc -(A / l ^ 2 * l ^ 2 * laplacian φ (l • x)) +
          a * l / radius a (l • x) * (A / l ^ 2 * l * (∂[(1 : Fin 2)] φ) (l • x)) +
          (a * l) ^ 2 / radius a (l • x) ^ 2 * (A / l ^ 2 * φ (l • x))
        = A * (-laplacian φ (l • x) + a / radius a (l • x) * (∂[(1 : Fin 2)] φ) (l • x) +
          a ^ 2 / radius a (l • x) ^ 2 * φ (l • x)) := by
          field_simp
      _ = radius a (l • x) * (A * ω (l • x)) := by
          rw [he]
          ring
  boundary := by
    subst hc
    intro x hx
    have : φ (l • x) = 0 := h.boundary _ (by
      rcases hx with h0 | h1
      · left
        simp [h0]
      · right
        simp only [PiLp.smul_apply, smul_eq_mul, h1]
        field_simp)
    simp [this]
  odd := by
    intro x hx
    have hlx : 0 ≤ (l • x) 1 := by
      simp only [PiLp.smul_apply, smul_eq_mul]
      exact mul_nonneg hl.le hx
    have hσ : l • coordinateReflection (0 : Fin 2) x =
        coordinateReflection (0 : Fin 2) (l • x) := by
      ext i
      fin_cases i <;> simp [coordinateReflection_apply_same]
    change A / l ^ 2 * φ (l • coordinateReflection (0 : Fin 2) x) = -(A / l ^ 2 * φ (l • x))
    rw [hσ, h.odd _ hlx]
    ring
  periodic := by
    subst hc
    intro x
    have hs : l • (x + EuclideanSpace.single 0 (2 / (a * l))) =
        l • x + EuclideanSpace.single 0 (2 / a) := by
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.single_apply, ite_true, mul_add]
        field_simp
      · simp
    change A / l ^ 2 * φ (l • (x + EuclideanSpace.single 0 (2 / (a * l)))) =
      A / l ^ 2 * φ (l • x)
    rw [hs, h.periodic]

/-- The velocity of the interface is the velocity of the rescaled system of
`RescaledSystem.lean`. -/
theorem rescaledVelocity_eq_velocity (F : VorticityStreamFields) (c t : ℝ) :
    rescaledVelocity c (fun q ↦ F.streamFunction q t) = fun x ↦ velocity F c x t := by
  funext x
  ext i
  fin_cases i
  · simp [rescaledVelocity, radius, radius]
  · simp [rescaledVelocity]

/-- **The velocity of a dilated stream function**: for `a l = c` the velocity of
`A l⁻² φ(l x)` at the scale `c` is `(A / l) u(l x)` with the velocity `u` of `φ` at the scale
`a`. Proof: the chain rule for the dilation, and the radius at the dilated point. -/
theorem rescaledVelocity_const_mul_comp_smul (hφ : Differentiable ℝ φ) (A : ℝ) (hl : l ≠ 0)
    (hc : a * l = c) (x : ℝ^2) :
    rescaledVelocity c (fun y ↦ A / l ^ 2 * φ (l • y)) x =
      (A / l) • rescaledVelocity a φ (l • x) := by
  subst hc
  have hd (i : Fin 2) : (∂[i] (fun y ↦ A / l ^ 2 * φ (l • y))) x =
      A / l ^ 2 * l * (∂[i] φ) (l • x) :=
    partialDeriv_const_mul_comp_smul i (A / l ^ 2) l (hφ _)
  ext i
  fin_cases i
  · simp only [rescaledVelocity, Fin.zero_eta, Fin.isValue, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, hd, ← radius_smul a l x]
    field_simp
  · simp only [rescaledVelocity, Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_one, hd]
    simp only [Matrix.cons_val_fin_one]
    field_simp

/-- **The strain of a dilated stream function**: the derivative along the wall at the wall point
of the first velocity component is `A` times that of `φ`. -/
theorem partialDeriv_rescaledVelocity_const_mul_comp_smul (hφ : Differentiable ℝ φ) (A : ℝ)
    (hc : c ≠ 0) (hd : DifferentiableAt ℝ (fun x ↦ rescaledVelocity 1 φ x 0) 0) :
    (∂[(0 : Fin 2)] (fun x ↦ rescaledVelocity c (fun y ↦ A / c ^ 2 * φ (c • y)) x 0)) 0 =
      A * (∂[(0 : Fin 2)] (fun x ↦ rescaledVelocity 1 φ x 0)) 0 := by
  set g : ℝ^2 → ℝ := fun x ↦ rescaledVelocity 1 φ x 0 with hg
  have hfun : (fun x ↦ rescaledVelocity c (fun y ↦ A / c ^ 2 * φ (c • y)) x 0) =
      fun x ↦ A / c * g (c • x) := by
    funext x
    rw [rescaledVelocity_const_mul_comp_smul hφ A hc (one_mul c) x, PiLp.smul_apply,
      smul_eq_mul]
  rw [hfun, partialDeriv_const_mul_comp_smul 0 (A / c) c (by rwa [smul_zero]), smul_zero]
  field_simp

end Euler.BoundaryBlowup
