/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.LocalTheory.NearWallVelocityStream
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# The velocity near the wall: representation, size and tangency

## Motivation

How is the velocity of the cell recovered from the weighted stream, how large is it, and is it
tangent to the wall? These are the properties of order zero that the local theory asks of a
velocity law (step 1 of the Euler outline, the local theory near the wall; question `bb-euler`).

## The idea

At the scale `1`, the velocity `u = (-φ_y + φ/r, φ_x)` of a cell stream `φ`, `r = 1 - y`, is
expressed through the weighted stream `ψ = φ r^{1/2}` where `r > 0`:

```text
u = r^{-1/2} ∇^⊥ψ + (2 r^{3/2})⁻¹ ψ e₀.
```

With the gradient bound of the localized stream this gives the size of the velocity on the
closed upper half-plane inside the disc of radius `3/8`: `|u| ≤ C sup |f|` for data `f`
continuous and bounded on the closed upper half-plane. The normal component `u₁ = φ_x` vanishes
on the wall, where `φ = 0`.

Only the values of the vorticity in the cell enter the equation of the cell stream, so data
given on the closed upper half-plane may be replaced by their even extension, which is
continuous on the plane.

## Main results

* `rescaledVelocity_eq_weightedStream`: the formula for `u`, for **all** `C²` streams at the
  points with `r > 0`.
* `exists_norm_rescaledVelocity_le`: `|u| ≤ C B` on the closed upper half-plane inside the disc
  of radius `3/8`, for **all** data continuous on the closed upper half-plane with `|f| ≤ B`
  there and all cell streams of the data at the scale one.
* `rescaledVelocity_apply_one_eq_zero`: tangency on the wall, for **all** scales and cell
  streams.
* `contDiffAt_rescaledVelocity_of_mul_ne`, `contDiffAt_rescaledVelocity`: the velocity of a `C²`
  stream is `C¹` off the axis (**all** scales; the second is the scale one).
* `IsRescaledStream.congr_vorticity`, `IsRescaledStream.evenReflection`: a cell stream of `f` is
  a cell stream of every function equal to `f` in the cell, and of the even extension of `f`
  (**all** scales).

## Relations

The bounds of `∇^⊥ψ` and of `ψ` are `norm_planarStreamVelocity_weightedStream_le` and
`abs_weightedStream_le` (`NearWallVelocityStream.lean`). The derivative of the factor `r^{1/2}`
is `partialDeriv_integratingFactor` (`IntegratingFactor.lean`).

`NearWallVelocityWeights.lean` differentiates the formula for `u`. The other files on the
velocity near the wall use `IsRescaledStream.evenReflection` to pass to continuous data and
`contDiffAt_rescaledVelocity` to replace derivatives within the half-plane by derivatives.
`WallLawVelocity.lean` transfers the size bound to the cut-off velocity
(`exists_norm_cutVelocity_le`), and `Stability/Rate.lean` and `Stability/SplitConstruction.lean`
use `IsRescaledStream.congr_vorticity`.

## What stays open

The constant `C` is not computed. The size bound is inside the disc of radius `3/8`.
-/

@[expose] public noncomputable section

open Set Filter Metric GreenFunction SobolevSpace IncompressibleFlow
open scoped Topology

open PDE (partialDeriv_mul)
open PDE.Analysis (evenReflection evenReflection_of_nonneg continuous_evenReflection)

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

set_option quotPrecheck false in
local notation "H̄" => {y : ℝ^2 | 0 ≤ y 1}

variable {c : ℝ} {f g φ : ℝ^2 → ℝ}

/-- The cell stream depends only on the values of the vorticity in the cell. -/
theorem IsRescaledStream.congr_vorticity (hφ : IsRescaledStream c f φ)
    (hfg : ∀ x ∈ rescaledDomain c, g x = f x) : IsRescaledStream c g φ where
  contDiff := hφ.contDiff
  equation x hx := by rw [hfg x hx]; exact hφ.equation x hx
  boundary := hφ.boundary
  odd := hφ.odd
  periodic := hφ.periodic

/-- A cell stream of `f` is a cell stream of the even extension of `f` from the closed upper
half-plane. -/
theorem IsRescaledStream.evenReflection (hφ : IsRescaledStream c f φ) :
    IsRescaledStream c (evenReflection f) φ :=
  hφ.congr_vorticity fun _ hx ↦ evenReflection_of_nonneg hx.2.1.le

/-- **The velocity in terms of the weighted stream**: where `r = 1 - y > 0`,
`u = r^{-1/2} ∇^⊥ψ + (2 r^{3/2})⁻¹ ψ e₀`. -/
theorem rescaledVelocity_eq_weightedStream (hφ : ContDiff ℝ 2 φ) {x : ℝ^2} (hx : 0 < radius 1 x) :
    rescaledVelocity 1 φ x =
      (integratingFactor 1 x)⁻¹ • planarStreamVelocity (weightedStream 1 φ) x +
        ((2 * integratingFactor 1 x ^ 3)⁻¹ * weightedStream 1 φ x) •
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  have hs : 0 < integratingFactor 1 x := Real.sqrt_pos.mpr hx
  have hs2 : integratingFactor 1 x ^ 2 = radius 1 x := Real.sq_sqrt hx.le
  have hd : ∀ i : Fin 2, (∂[i] (weightedStream 1 φ)) x =
      (∂[i] φ) x * integratingFactor 1 x + φ x * (∂[i] (integratingFactor 1)) x := fun i ↦
    partialDeriv_mul (f := φ) (g := integratingFactor 1) (hφ.differentiable (by norm_num) x)
      ((contDiffAt_integratingFactor hx).differentiableAt (by norm_num))
  have hrad : radius 1 x = integratingFactor 1 x ^ 2 := hs2.symm
  have hψ : weightedStream 1 φ x = φ x * integratingFactor 1 x := rfl
  ext i
  fin_cases i
  · simp only [rescaledVelocity, Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
      planarStreamVelocity_apply_zero, hd, partialDeriv_integratingFactor hx, hrad, hψ, smul_eq_mul]
    simp
    field_simp
    ring
  · simp only [rescaledVelocity, Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
      planarStreamVelocity_apply_one, hd, partialDeriv_integratingFactor hx, smul_eq_mul]
    simp
    field_simp

/-- **Tangency**: the normal component `u₁ = φ_x` of the velocity vanishes on the wall. -/
theorem rescaledVelocity_apply_one_eq_zero {ω : ℝ^2 → ℝ} (hφ : IsRescaledStream c ω φ)
    {x : ℝ^2} (hx : x 1 = 0) : rescaledVelocity c φ x 1 = 0 := by
  set v : ℝ^2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hd := ((hφ.contDiff.differentiable (by norm_num)) x).hasFDerivAt.hasLineDerivAt v
  have h0 : HasLineDerivAt ℝ φ 0 x v := by
    have hz : (fun t : ℝ ↦ φ (x + t • v)) = fun _ ↦ 0 := by
      funext t
      exact hφ.boundary _ (Or.inl (by simp [v, hx]))
    unfold HasLineDerivAt
    rw [hz]
    exact hasDerivAt_const _ _
  have h := hd.unique h0
  simpa [rescaledVelocity, PDE.partialDeriv, v] using h

/-- The velocity at the scale `c` is `C¹` off the axis `c y = 1`, where the wall radius
`1 - c y` vanishes. -/
theorem contDiffAt_rescaledVelocity_of_mul_ne (hφ : ContDiff ℝ 2 φ) {c : ℝ} {x : ℝ^2}
    (hx : c * x 1 ≠ 1) : ContDiffAt ℝ 1 (rescaledVelocity c φ) x := by
  have hr : 1 - c * x 1 ≠ 0 := sub_ne_zero.2 hx.symm
  have hw : ContDiffAt ℝ 1 (fun y : ℝ^2 ↦ c / radius c y) x :=
    contDiffAt_const.div (contDiffAt_const.sub (contDiffAt_const.mul
      (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff.contDiffAt)) hr
  have h0 : ContDiff ℝ 1 (∂[(0 : Fin 2)] φ) := hφ.partialDeriv 0
  have h1 : ContDiff ℝ 1 (∂[(1 : Fin 2)] φ) := hφ.partialDeriv 1
  refine contDiffAt_piLp' 2 fun i ↦ ?_
  fin_cases i
  · simpa [rescaledVelocity] using
      h1.contDiffAt.neg.add (hw.mul (hφ.of_le (by norm_num)).contDiffAt)
  · simpa [rescaledVelocity] using h0.contDiffAt

/-- The velocity is `C¹` below the axis `y = 1`. -/
theorem contDiffAt_rescaledVelocity (hφ : ContDiff ℝ 2 φ) {x : ℝ^2} (hx : x 1 < 1) :
    ContDiffAt ℝ 1 (rescaledVelocity 1 φ) x :=
  contDiffAt_rescaledVelocity_of_mul_ne hφ (by rw [one_mul]; exact hx.ne)

/-- **The size of the velocity near the wall.** For data `f` continuous on the closed upper
half-plane with `|f| ≤ B` there, the velocity of the cell stream is at most `C B` on the
closed upper half-plane inside the disc of radius `3/8`. It is the bound of order zero of the
velocity law. Proof: the formula for `u` in terms of the weighted stream, the bounds
`|∇^⊥ψ| ≤ K B` and `|ψ| ≤ B/4`, and `r ≥ 5/8` on the disc. -/
theorem exists_norm_rescaledVelocity_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f φ : ℝ^2 → ℝ} {B : ℝ}, ContinuousOn f H̄ →
      (∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ B) → IsRescaledStream 1 f φ →
      ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ ≤ 3 / 8 → ‖rescaledVelocity 1 φ x‖ ≤ C * B := by
  obtain ⟨χ, hχ⟩ := exists_isWallCutoff (a := 1 / 2) (b := 3 / 4) (by norm_num) (by norm_num)
    (by norm_num)
  set K := wallSourceConst (3 / 4) + 4 * (wallSourceConst (3 / 4) + 1 / 4) / (1 / 2 - 3 / 8)
  refine ⟨2 * K + 1, by norm_num [K, wallSourceConst], ?_⟩
  intro f φ B hf hB hφ x hx hxρ
  -- The even extension of the datum is continuous on the plane and has the same cell stream.
  have hF : Continuous (evenReflection f) :=
    continuous_evenReflection hf
  have hFB : ∀ y : ℝ^2, 0 ≤ y 1 → |evenReflection f y| ≤ B := fun y hy ↦ by
    rw [evenReflection_of_nonneg hy]
    exact hB y hy
  have hφF := hφ.evenReflection
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x hx)
  -- The bounds of `∇^⊥ψ` and of `ψ`, and `r ≥ 5/8` on the disc of radius `3/8`.
  have hP := norm_planarStreamVelocity_weightedStream_le hχ hφF hF hFB
    (by norm_num : (3 / 8 : ℝ) < 1 / 2) hx hxρ
  have hψ := abs_weightedStream_le hφF hFB hx (by linarith)
  have hx1 : x 1 ≤ 3 / 8 :=
    ((le_abs_self _).trans (by simpa using PiLp.norm_apply_le x 1)).trans hxρ
  have hr : 5 / 8 ≤ radius 1 x := by unfold radius; linarith
  have hr0 : 0 < radius 1 x := by linarith
  have hs : 0 < integratingFactor 1 x := Real.sqrt_pos.mpr hr0
  have hs2 : integratingFactor 1 x ^ 2 = radius 1 x := Real.sq_sqrt hr0.le
  have hs1 : 1 / 2 ≤ integratingFactor 1 x := by nlinarith
  -- The formula `u = r^{-1/2} ∇^⊥ψ + (2 r^{3/2})⁻¹ ψ e₀` and the bounds of its two weights.
  rw [rescaledVelocity_eq_weightedStream hφ.contDiff hr0]
  have hinv : (integratingFactor 1 x)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hs (by norm_num)]
    linarith
  have hs3 : 1 / 8 ≤ integratingFactor 1 x ^ 3 := by nlinarith
  have h2 : (2 * integratingFactor 1 x ^ 3)⁻¹ ≤ 4 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  have hc : |(2 * integratingFactor 1 x ^ 3)⁻¹ * weightedStream 1 φ x| ≤ B := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * integratingFactor 1 x ^ 3)⁻¹)]
    nlinarith [abs_nonneg (weightedStream 1 φ x)]
  calc ‖(integratingFactor 1 x)⁻¹ • planarStreamVelocity (weightedStream 1 φ) x +
        ((2 * integratingFactor 1 x ^ 3)⁻¹ * weightedStream 1 φ x) •
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖
      ≤ (integratingFactor 1 x)⁻¹ * ‖planarStreamVelocity (weightedStream 1 φ) x‖ +
          |(2 * integratingFactor 1 x ^ 3)⁻¹ * weightedStream 1 φ x| := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_smul, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
    _ ≤ 2 * (K * B) + B := by
        gcongr
    _ = (2 * K + 1) * B := by ring

end Euler.BoundaryBlowup
