/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.RescaledSystem
import PDE.FDeriv.Calculus
import PDE.FDeriv.Laplacian.Product
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The integrating factor of the rescaled elliptic equation

## Motivation

The stream function equation of the rescaled Euler system has a first-order term that the
Poisson equation of the half-plane does not have. How is it turned into a Poisson equation with
a lower-order term, so that the kernel of the half-plane can be used? (step 2 of the Euler
outline, the elliptic estimates; question `bb-euler`)

## The idea

The rescaled stream function equation of (6.13),
`-Δφ + (C_l / r) φ_y + (C_l² / r²) φ = r ω` with `r = 1 - C_l y`, has a first-order term. Chen and
Hou, Part I (6.16), remove it with the integrating factor `r^{1/2}`: since
`∂_y r^{1/2} = -C_l r^{-1/2} / 2` and `∂_y² r^{1/2} = -C_l² r^{-3/2} / 4`,

```text
-Δ φ† = Ω† - (a C_l² / r²) φ†,   φ† = φ r^{1/2},   Ω† = ω r^{3/2},   a = 3/4.
```

The cross term `2 ∇φ · ∇r^{1/2}` of the Laplacian of the product cancels the first-order term,
and the Laplacian of `r^{1/2}` changes the coefficient of the zeroth-order term. The module
proves the operator identity behind (6.16) at every point where `r > 0`; the equation (6.16)
follows from it when `φ` solves the stream function equation.

## Main results

* `integratingFactor`: the function `r^{1/2} = (1 - C_l y)^{1/2}` (definition).
* `contDiffAt_integratingFactor`: it is `C²` at every point with `r > 0` (**all** `C_l`).
* `partialDeriv_integratingFactor`: `∂_x r^{1/2} = 0` and `∂_y r^{1/2} = -C_l / (2 r^{1/2})`
  (**all** `C_l`, points with `r > 0`).
* `laplacian_integratingFactor`: `Δ r^{1/2} = -C_l² / (4 r^{3/2})` (**all** `C_l`, points with
  `r > 0`).
* `laplacian_mul_integratingFactor`: the operator identity
  `-Δ(φ r^{1/2}) = r^{1/2} (-Δφ + (C_l / r) φ_y + (C_l² / r²) φ) - (3/4) (C_l² / r²) φ r^{1/2}`
  for **all** functions `φ` that are `C²` at a point with `r > 0`.

## Relations

The radius `radius` is from `RescaledSystem.lean`; the Laplacian of a product is a lemma of
PDEAtlas.

The operator identity gives the Poisson equation of the weighted stream function in
`neg_laplacian_localizedStream` (`Localized/Setting.lean`), in `neg_laplacian_wallStream`
(`LocalTheory/NearWallVelocityRepresentation.lean`) and in
`isRescaledStream_add_vorticityCorrection` (`LocalTheory/CellStreamLower.lean`). The derivatives
of the factor enter the velocity of the weighted stream function
(`rescaledVelocity_eq_weightedStream` in `LocalTheory/NearWallVelocitySize.lean`,
`partialDeriv_inverseFactor` in `Velocity/RescaledVelocity.lean`) and the Hessian estimate
(`mixedDeriv_weightedStream_zero` in `Localized/Hessian.lean`). Thirty-five modules of
`Localized`, `Velocity`, `LocalTheory` and `Stability` use `integratingFactor` as the weight of
the stream function.

## What stays open

The equation (6.16) for a solution of the stream function equation is not stated in this
module: the modules that use the identity substitute the equation themselves.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.16).
-/

@[expose] public section

open PDE (laplacian partialDeriv)

open PDE (laplacian_mul partialDeriv_comp_coord partialDeriv_congr_nhds)

open PDE (partialDeriv_const)

namespace Euler.BoundaryBlowup

open EuclideanSpace Filter
open Boussinesq
open scoped Topology

set_option linter.missingDocs true

noncomputable section

/-- The integrating factor `r^{1/2} = (1 - C_l y)^{1/2}`. -/
def integratingFactor (Cl : ℝ) (x : ℝ^2) : ℝ :=
  Real.sqrt (radius Cl x)

/-- The one-variable profile `s ↦ (1 - C_l s)^{1/2}` of the integrating factor. -/
private def factorProfile (Cl s : ℝ) : ℝ :=
  Real.sqrt (1 - Cl * s)

private theorem hasDerivAt_affine (Cl s : ℝ) : HasDerivAt (fun σ : ℝ ↦ 1 - Cl * σ) (-Cl) s := by
  simpa using ((hasDerivAt_id s).const_mul Cl).const_sub 1

private theorem hasDerivAt_factorProfile {Cl s : ℝ} (hs : 0 < 1 - Cl * s) :
    HasDerivAt (factorProfile Cl) (-Cl / (2 * Real.sqrt (1 - Cl * s))) s :=
  (hasDerivAt_affine Cl s).sqrt hs.ne'

private theorem hasDerivAt_deriv_factorProfile {Cl s : ℝ} (hs : 0 < 1 - Cl * s) :
    HasDerivAt (deriv (factorProfile Cl))
      (-Cl ^ 2 / (4 * ((1 - Cl * s) * Real.sqrt (1 - Cl * s)))) s := by
  have hnear : deriv (factorProfile Cl) =ᶠ[𝓝 s]
      fun σ ↦ -Cl / 2 * (Real.sqrt (1 - Cl * σ))⁻¹ := by
    have hopen : ∀ᶠ σ in 𝓝 s, 0 < 1 - Cl * σ :=
      (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt.eventually
        (lt_mem_nhds hs)
    filter_upwards [hopen] with σ hσ
    rw [(hasDerivAt_factorProfile hσ).deriv]
    ring
  have hsq := (hasDerivAt_affine Cl s).sqrt hs.ne'
  have hinv := hsq.inv (Real.sqrt_pos.2 hs).ne'
  have hg := hinv.const_mul (-Cl / 2)
  refine (hg.congr_of_eventuallyEq hnear).congr_deriv ?_
  have hr : Real.sqrt (1 - Cl * s) ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  rw [show Real.sqrt (1 - Cl * s) ^ 2 = 1 - Cl * s from Real.sq_sqrt hs.le]
  have h1 : 1 - Cl * s ≠ 0 := hs.ne'
  field_simp
  ring

private theorem integratingFactor_eq_comp (Cl : ℝ) :
    integratingFactor Cl = fun x : ℝ^2 ↦ factorProfile Cl (x 1) := by
  funext x
  rfl

/-- The integrating factor is `C²` where `r > 0`. -/
theorem contDiffAt_integratingFactor {Cl : ℝ} {x : ℝ^2} (hx : 0 < radius Cl x) :
    ContDiffAt ℝ 2 (integratingFactor Cl) x := by
  have hlin : ContDiffAt ℝ 2 (fun y : ℝ^2 ↦ 1 - Cl * y 1) x :=
    (contDiff_const.sub (contDiff_const.mul
      (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff)).contDiffAt
  exact hlin.sqrt hx.ne'

/-- The derivatives of the integrating factor: `∂_x r^{1/2} = 0` and
`∂_y r^{1/2} = -C_l / (2 r^{1/2})`. -/
theorem partialDeriv_integratingFactor {Cl : ℝ} {x : ℝ^2} (hx : 0 < radius Cl x) (i : Fin 2) :
    (∂[i] (integratingFactor Cl)) x =
      if i = 1 then -Cl / (2 * integratingFactor Cl x) else 0 := by
  rw [integratingFactor_eq_comp,
    partialDeriv_comp_coord i 1 (hasDerivAt_factorProfile hx).differentiableAt,
    (hasDerivAt_factorProfile hx).deriv]
  fin_cases i <;> simp [factorProfile]

/-- The Laplacian of the integrating factor is `-C_l² / (4 r^{3/2})`. -/
theorem laplacian_integratingFactor {Cl : ℝ} {x : ℝ^2} (hx : 0 < radius Cl x) :
    laplacian (integratingFactor Cl) x =
      -Cl ^ 2 / (4 * (radius Cl x * integratingFactor Cl x)) := by
  have hopen : ∀ᶠ y in 𝓝 x, 0 < radius Cl y := by
    have hc : Continuous (radius Cl) := by unfold radius; fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds hx)
  have hfirst (i : Fin 2) : (fun y ↦ (∂[i] (integratingFactor Cl)) y) =ᶠ[𝓝 x]
      fun y ↦ (if i = 1 then (1 : ℝ) else 0) • deriv (factorProfile Cl) (y 1) := by
    filter_upwards [hopen] with y hy
    rw [integratingFactor_eq_comp,
      partialDeriv_comp_coord i 1 (hasDerivAt_factorProfile hy).differentiableAt]
  unfold laplacian
  rw [Fin.sum_univ_two, partialDeriv_congr_nhds 0 (hfirst 0), partialDeriv_congr_nhds 1 (hfirst 1)]
  simp only [Fin.isValue, zero_ne_one, ↓reduceIte, zero_smul, partialDeriv_const,
    one_smul, zero_add]
  rw [partialDeriv_comp_coord 1 1 (hasDerivAt_deriv_factorProfile hx).differentiableAt,
    (hasDerivAt_deriv_factorProfile hx).deriv]
  simp [integratingFactor, radius]

/-- **The operator identity behind (6.16).** For a function `φ` that is `C²` at a point where
`r = 1 - C_l y > 0`,
`-Δ(φ r^{1/2}) = r^{1/2} (-Δφ + (C_l / r) φ_y + (C_l² / r²) φ) - (3/4) (C_l² / r²) φ r^{1/2}`.
It turns the stream function equation of the rescaled system into a Poisson equation for
`φ r^{1/2}` with a zeroth-order term. Proof: the Laplacian of a product, with the first
derivatives and the Laplacian of `r^{1/2}`. -/
theorem laplacian_mul_integratingFactor {Cl : ℝ} {φ : ℝ^2 → ℝ} {x : ℝ^2}
    (hφ : ContDiffAt ℝ 2 φ x) (hx : 0 < radius Cl x) :
    -laplacian (fun y ↦ φ y * integratingFactor Cl y) x =
      integratingFactor Cl x *
          (-laplacian φ x + Cl / radius Cl x * (∂[(1 : Fin 2)] φ) x +
            Cl ^ 2 / radius Cl x ^ 2 * φ x) -
        3 / 4 * (Cl ^ 2 / radius Cl x ^ 2) * (φ x * integratingFactor Cl x) := by
  rw [laplacian_mul hφ (contDiffAt_integratingFactor hx), Fin.sum_univ_two,
    partialDeriv_integratingFactor hx 0, partialDeriv_integratingFactor hx 1,
    laplacian_integratingFactor hx]
  have hq : 0 < integratingFactor Cl x := Real.sqrt_pos.2 hx
  have hsq : integratingFactor Cl x ^ 2 = radius Cl x := Real.sq_sqrt hx.le
  simp only [Fin.isValue, zero_ne_one, ↓reduceIte, mul_zero, zero_add]
  have hr : radius Cl x ≠ 0 := hx.ne'
  rw [← hsq]
  field_simp
  ring

end

end Euler.BoundaryBlowup
