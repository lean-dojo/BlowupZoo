/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.Stokes.Ball.Normalization

/-!
# The Bessel basis of the ball: eigenvalue equation, scaling and the zero mode

## Motivation

`besselBasis R k l α` is the divergence-free basis function of the ball `B(0, R)` in the
normalization of Hou, Wang and Yang, a fixed multiple of `mode R k l α`. Which statements about
the modes hold for the basis functions as they stand, without going back to the modes?

## The idea

A basis function is its mode times a constant, and at the meridional root `α = 0` it is the
constant field `e_z`. The weak eigenvalue equation is linear in the field, so it passes from
the mode to the basis function, and for `e_z` both sides vanish. The constant of the meridional
family is `c_Y R^(-(l-1))` and the mode of radius `R` at `R y` is `R^(l-1)` times the mode of
the unit ball at `y`, so the powers of `R` cancel: the basis of `B(0, R)` is the basis of the
unit ball in the variable `x / R`. The same happens in the azimuthal family with `R^l`.

## Main results

All of them hold for every radius, kind, degree and root in the stated ranges (scope: all).

* `besselBasis_weak_eigen`: `∫ ∇ψ : ∇v = (α / R)² ∫ ⟪ψ, v⟫` for `ψ = besselBasis R k l α` at a
  root `α`, against every weakly divergence-free `v`.
* `besselBasis_smul`: `besselBasis R k l α (R • y) = besselBasis 1 k l α y`.
* `exists_besselBasis_ne_zero`: a basis function of degree `l ≥ 1` at `α > 0` is not identically
  zero, unless it is meridional with `α² = l(l-1)(l+2)`.
* `zeroMode_point`: `e_z = cos θ e_r - sin θ e_θ`.

## Relations

These are `mode_weak_eigen`, `zeroMode_weak_eigen`, `mode_meridional_smul`,
`mode_azimuthal_smul` and `exists_mode_ne_zero` of LeanPDE, moved to `besselBasis` through
`besselBasis_eq_besselBasisScale_smul`.
`NavierStokes.Nonuniqueness.Exact.Ball.isWeakEigen_meridional`, `isWeakEigen_azimuthal`,
`isWeakEigen_zeroMode` and `besselBasis_scaling_parity` state Lemma 4 and Remark 11 of the paper
with them.

## What stays open

At a meridional root with `α² = l(l-1)(l+2)` the basis function vanishes while the mode does
not. Whether such a root exists is not decided here. Below `100` there is none; BlowupZoo proves
it (`NavierStokes.Nonuniqueness.Exact.Ball.sq_ne_of_isRoot_of_lt`).

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3): Lemma 4 and Remark 11, p. 62.
-/

@[expose] public noncomputable section

open MeasureTheory PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open PDE (partialDeriv)
open scoped RealInnerProductSpace

namespace PDE.Fluid.Stokes.Ball

/-- **The weak eigenvalue equation of a basis function.** For a root `α` of the boundary
function, `besselBasis R k l α` satisfies `∫ ∇ψ : ∇v = (α / R)² ∫ ⟪ψ, v⟫` on `B(0, R)` against
every weakly divergence-free field `v` with integrable components and weak derivatives. At the
meridional root `α = 0` the basis function is `e_z` and the eigenvalue is `0`. -/
theorem besselBasis_weak_eigen {R : ℝ} (hR : 0 < R) {k : ModeKind} {l : ℕ} {α : ℝ}
    (hα : boundaryFunction k l α = 0) {v : ℝ^3 → ℝ^3} {Dv : Fin 3 → Fin 3 → ℝ^3 → ℝ}
    (hv : ∀ i, IntegrableOn (fun x ↦ v x i) (Metric.ball (0 : ℝ^3) R))
    (hDv : ∀ i j, IntegrableOn (Dv i j) (Metric.ball (0 : ℝ^3) R))
    (hweak : ∀ i j, SobolevSpace.HasWeakDerivativeOn (Metric.ball (0 : ℝ^3) R) [j]
      (fun x ↦ v x i) (Dv i j))
    (hdiv : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^3) R)), ∑ i, Dv i i x = 0) :
    ∫ x in Metric.ball (0 : ℝ^3) R,
        ∑ i, ∑ j, ∂[j] (fun y ↦ besselBasis R k l α y i) x * Dv i j x =
      (α / R) ^ 2 * ∫ x in Metric.ball (0 : ℝ^3) R, ⟪besselBasis R k l α x, v x⟫ := by
  by_cases h : k = .azimuthal ∨ α ≠ 0
  · rw [besselBasis_eq_besselBasisScale_smul R h]
    set c := besselBasisScale R k l α
    have hψ (i j : Fin 3) (x : ℝ^3) : ∂[j] (fun y ↦ (c • mode R k l α y) i) x =
        c * ∂[j] (fun y ↦ mode R k l α y i) x := by
      simp only [PiLp.smul_apply, smul_eq_mul]
      exact partialDeriv_const_smul c
    simp only [Pi.smul_apply, hψ, real_inner_smul_left, mul_assoc, ← Finset.mul_sum,
      integral_const_mul]
    rw [mode_weak_eigen hR hα hv hDv hweak hdiv]
    ring
  · obtain ⟨rfl, rfl⟩ : k = .meridional ∧ α = 0 := by
      cases k
      · exact ⟨rfl, by simpa using h⟩
      · exact absurd (Or.inl rfl) h
    rw [besselBasis_meridional_zero, zero_div, zero_pow two_ne_zero]
    exact zeroMode_weak_eigen R Dv v

/-- **Scaling.** The basis function of the ball of radius `R` at `R • y` is the basis function
of the unit ball at `y`: the basis of `B(0, R)` is the basis of the unit ball in the variable
`x / R`. -/
theorem besselBasis_smul {R : ℝ} (hR : R ≠ 0) (k : ModeKind) (l : ℕ) (α : ℝ) (y : ℝ^3) :
    besselBasis R k l α (R • y) = besselBasis 1 k l α y := by
  cases k with
  | meridional =>
    by_cases hα : α = 0
    · simp only [besselBasis, hα, ↓reduceIte, zeroMode]
    · simp only [besselBasis, hα, ↓reduceIte, Pi.smul_apply, mode_meridional_smul hR, smul_smul,
        one_pow, inv_one, mul_one]
      rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hR), mul_one]
  | azimuthal =>
    simp only [besselBasis, Pi.smul_apply, mode_azimuthal_smul hR, smul_smul, one_pow, inv_one,
      mul_one]
    rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hR), mul_one]

/-- A basis function of degree `l ≥ 1` at `α > 0` does not vanish identically on the ball, unless
it is meridional with `α² = l(l-1)(l+2)`, where its coefficients `A` and `B` both vanish. -/
theorem exists_besselBasis_ne_zero {R : ℝ} (hR : 0 < R) {k : ModeKind} {l : ℕ} (hl : 1 ≤ l)
    {α : ℝ} (hα : 0 < α) (hγ : k = .meridional → α ^ 2 ≠ l * (l - 1) * (l + 2)) :
    ∃ x ∈ Metric.ball (0 : ℝ^3) R, besselBasis R k l α x ≠ 0 := by
  obtain ⟨x, hx, hne⟩ := exists_mode_ne_zero hR k hl hα.ne'
  refine ⟨x, hx, ?_⟩
  rw [besselBasis_eq_besselBasisScale_smul R (Or.inr hα.ne'), Pi.smul_apply]
  refine smul_ne_zero ?_ hne
  cases k with
  | meridional => exact besselBasisScale_meridional_ne_zero hR.ne' hl hα.ne' (hγ rfl)
  | azimuthal => exact (besselBasisScale_azimuthal_pos hR hα l).ne'

/-- **The zero mode in the spherical frame**: `e_z = cos θ e_r - sin θ e_θ`, the field
`(cos θ, -sin θ, 0)` in the components along `e_r`, `e_θ`, `e_φ`. -/
theorem zeroMode_point (r θ φ : ℝ) :
    zeroMode (point r θ φ) = Real.cos θ • radialFrame θ φ - Real.sin θ • polarFrame θ φ := by
  have h := Real.cos_sq_add_sin_sq θ
  ext i
  fin_cases i
  · simp [zeroMode, radialFrame, polarFrame]
    ring
  · simp [zeroMode, radialFrame, polarFrame]
    ring
  · simp [zeroMode, radialFrame, polarFrame]
    linear_combination (-1 : ℝ) * h

end PDE.Fluid.Stokes.Ball
