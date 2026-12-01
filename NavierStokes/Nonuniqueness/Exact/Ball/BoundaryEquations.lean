/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Bessel.HalfInteger
public import Upstream.PDEAtlas.Analysis.Scalar.Powers.ThreeHalves
public import PDE.Fluid.Stokes.Ball.RootFunctions

/-!
# The root equations (6.3) and (6.4) of the ball modes

## Motivation

Lemma 4 of Hou, Wang and Yang (arXiv:2509.25116v3, p. 62) gives the eigenvalues of the ball as
the squares of the positive roots of two equations in `J_{l+1/2}`, (6.3) and (6.4). LeanPDE has
the roots as zeros of two boundary functions in the spherical Bessel functions `j_l`. Are the
printed equations and LeanPDE's functions the same, root for root?

## The idea

Yes. Write `J = J_{l+1/2}` and `j̃_l(r) = J(r) / r^(3/2)`. With `J(r) = √(2r/π) j_l(r)` and
`J' = ((l + 1/2) / r) J - J_{l+3/2}`, the left side of (6.3) is `√(2r/π) (l j_l - r j_{l+1})`
and the left side of (6.4) is `-√(2/π)` times
`((l-1)(2l+1) - r²) r j_l + (r² - l(l-1)(l+2)) j_{l+1}`. These are LeanPDE's
`azimuthalBoundaryJ` and `meridionalBoundaryJ` times factors that do not vanish for `r > 0`. The
forms of Remark 13 come out the same way, with `J' = J_{l-1/2} - ((l + 1/2) / r) J` instead.

## Main results

All of them hold for every degree `l` and every `r > 0` (scope: all).

* `jTilde`, `lhs63`, `lhs64`: the function `j̃_l` and the left sides of (6.3) and (6.4), as
  printed.
* `hasDerivAt_besselJ_add_half`, `lhs63_eq`, `lhs64_mul_rpow`: Remark 13 (p. 77): the recurrence for
  `J'_{l+1/2}` and the two equations rewritten with `J_{l-1/2}` and `J_{l+1/2}`.
* `two_mul_add_one_mul_jTilde`: the recurrence of Section 7.5 (p. 69).
* `jTilde_eq`, `hasDerivAt_jTilde`: `j̃_l = √(2/π) j_l / r` and its derivative.
* `lhs63_eq_azimuthalBoundaryJ`, `lhs64_eq_meridionalBoundaryJ`, `lhs63_eq_zero_iff`,
  `lhs64_eq_zero_iff`: the printed equations are LeanPDE's boundary functions up to nonvanishing
  factors, so they have the same positive roots.

## Relations

The Bessel functions are `Real.besselJ` of `Upstream/PDEAtlas/Analysis/SpecialFunctions/Bessel/`,
with `besselJ_add_half` for the link to `sphericalBesselJ`. The boundary functions are
`PDE.Fluid.Stokes.Ball.boundaryFunction`, `azimuthalBoundaryJ` and `meridionalBoundaryJ`. The
modules `RootInterlacing` and `BesselEigenpairs` of this folder use `lhs63_eq_zero_iff` and
`lhs64_eq_zero_iff` to state the paper's lemmas with the printed equations and to prove them from
LeanPDE's theorems.

## What stays open

Nothing for `r > 0`. At `r = 0` the printed left sides are not used: `j̃_l` divides by
`r^(3/2)`.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3): Lemma 4 with (6.3) and (6.4), p. 62;
  Section 7.5, p. 69; Remark 13, p. 77.
-/

@[expose] public noncomputable section

open Real PDE.Analysis PDE.Analysis.SpecialFunctions PDE.Fluid.Stokes.Ball

namespace NavierStokes.Nonuniqueness.Exact.Ball

/-- `j̃_l(r) := J_{l+1/2}(r) / r^(3/2)`, the radial profile of Lemma 4 (v3, p. 62). -/
def jTilde (l : ℕ) (r : ℝ) : ℝ :=
  besselJ (l + 1 / 2) r / r ^ (3 / 2 : ℝ)

/-- The left side of (6.3) (v3, p. 62): `r J'_{l+1/2}(r) - (1/2) J_{l+1/2}(r)`. Its positive zeros
are the `α^Z_{l,m}` of Lemma 4. -/
def lhs63 (l : ℕ) (r : ℝ) : ℝ :=
  r * deriv (besselJ (l + 1 / 2)) r - 1 / 2 * besselJ (l + 1 / 2) r

/-- The left side of (6.4) (v3, p. 62):
`(r² - l(l-1)(l+2)) r j̃_l'(r) + (r² - l(l-1)) (r² - (l-1)(l+2)) j̃_l(r)`. Its positive zeros are
the `α^Y_{l,m}` of Lemma 4. -/
def lhs64 (l : ℕ) (r : ℝ) : ℝ :=
  (r ^ 2 - l * (l - 1) * (l + 2)) * r * deriv (jTilde l) r +
    (r ^ 2 - l * (l - 1)) * (r ^ 2 - (l - 1) * (l + 2)) * jTilde l r

/-- `j̃_l(r) = √(2/π) j_l(r) / r` for `r > 0`, in terms of the spherical Bessel function. -/
theorem jTilde_eq (l : ℕ) {r : ℝ} (hr : 0 < r) :
    jTilde l r = √(2 / π) * sphericalBesselJ l r / r := by
  have hs := (Real.sqrt_pos.mpr hr).ne'
  rw [jTilde, besselJ_add_half l hr.le, rpow_three_halves_eq_mul_sqrt hr.le,
    show 2 * r / π = 2 / π * r by ring, Real.sqrt_mul (by positivity)]
  field_simp

/-- The derivative of `j̃_l` at `r > 0`:
`j̃_l'(r) = (((l - 1) / r) J_{l+1/2}(r) - J_{l+3/2}(r)) / r^(3/2)`. -/
theorem hasDerivAt_jTilde (l : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (jTilde l)
      ((((l : ℝ) - 1) / r * besselJ (l + 1 / 2) r - besselJ (l + 3 / 2) r) / r ^ (3 / 2 : ℝ))
      r := by
  have hJ := hasDerivAt_besselJ ((l : ℝ) + 1 / 2) hr
  rw [show (l : ℝ) + 1 / 2 + 1 = l + 3 / 2 by ring] at hJ
  refine (hJ.div (hasDerivAt_rpow_three_halves hr) (Real.rpow_pos_of_pos hr _).ne').congr_deriv ?_
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 < s ∧ r = s ^ 2 :=
    ⟨√r, Real.sqrt_pos.mpr hr, (Real.sq_sqrt hr.le).symm⟩
  rw [rpow_three_halves_eq_mul_sqrt hr.le, Real.sqrt_sq hs.le]
  field_simp
  ring

/-- **Remark 13** (v3, p. 77), the recurrence: for `r > 0`,
`J'_{l+1/2}(r) = J_{l-1/2}(r) - ((l + 1/2) / r) J_{l+1/2}(r)`. It is the case `ν = l + 1/2` of
`Real.hasDerivAt_besselJ_sub_one`. -/
theorem hasDerivAt_besselJ_add_half (l : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (besselJ (l + 1 / 2))
      (besselJ (l - 1 / 2) r - (l + 1 / 2) / r * besselJ (l + 1 / 2) r) r := by
  have h := hasDerivAt_besselJ_sub_one ((l : ℝ) + 1 / 2) hr
  rwa [show (l : ℝ) + 1 / 2 - 1 = l - 1 / 2 by ring] at h

/-- **Remark 13** (v3, p. 77), equation (6.3) rewritten: for `k > 0` its left side is
`k J_{l-1/2}(k) - (l + 1) J_{l+1/2}(k)`. -/
theorem lhs63_eq (l : ℕ) {k : ℝ} (hk : 0 < k) :
    lhs63 l k = k * besselJ (l - 1 / 2) k - (l + 1) * besselJ (l + 1 / 2) k := by
  rw [lhs63, (hasDerivAt_besselJ_add_half l hk).deriv]
  field_simp
  ring

/-- **Remark 13** (v3, p. 77), equation (6.4) rewritten: for `k > 0` its left side times
`k^(3/2)` is `k (k² - l(l-1)(l+2)) J_{l-1/2}(k) +
(k⁴ - l(2l+1) k² + l(l-1)(l+2)(2l+1)) J_{l+1/2}(k)`. -/
theorem lhs64_mul_rpow (l : ℕ) {k : ℝ} (hk : 0 < k) :
    lhs64 l k * k ^ (3 / 2 : ℝ) =
      k * (k ^ 2 - l * (l - 1) * (l + 2)) * besselJ (l - 1 / 2) k +
        (k ^ 4 - l * (2 * l + 1) * k ^ 2 + l * (l - 1) * (l + 2) * (2 * l + 1)) *
          besselJ (l + 1 / 2) k := by
  have h := two_mul_self_mul_besselJ ((l : ℝ) + 1 / 2) k
  rw [show (l : ℝ) + 1 / 2 - 1 = l - 1 / 2 by ring,
    show (l : ℝ) + 1 / 2 + 1 = l + 3 / 2 by ring] at h
  have hpos := (Real.rpow_pos_of_pos hk (3 / 2)).ne'
  have e : ∀ a b c d P : ℝ, P ≠ 0 → (a * (b / P) + c * (d / P)) * P = a * b + c * d := by
    intro a b c d P hP
    field_simp
  rw [lhs64, (hasDerivAt_jTilde l hk).deriv, jTilde, e _ _ _ _ _ hpos]
  generalize besselJ (l - 1 / 2) k = Jm at h ⊢
  generalize besselJ (l + 1 / 2) k = J at h ⊢
  generalize besselJ (l + 3 / 2) k = Jp at h ⊢
  have hkN : k * (((l : ℝ) - 1) / k * J - Jp) = (l - 1) * J - k * Jp := by field_simp
  linear_combination (k ^ 2 - l * (l - 1) * (l + 2)) * hkN + (k ^ 2 - l * (l - 1) * (l + 2)) * h

/-- The recurrence of Section 7.5 (v3, p. 69): for `r > 0`,
`(2l + 1) J_{l+1/2}(r) / r^(3/2) = J_{l-1/2}(r) / r^(1/2) + J_{l+3/2}(r) / r^(1/2)`. -/
theorem two_mul_add_one_mul_jTilde (l : ℕ) {r : ℝ} (hr : 0 < r) :
    (2 * l + 1) * jTilde l r = besselJ (l - 1 / 2) r / √r + besselJ (l + 3 / 2) r / √r := by
  have h := two_mul_self_mul_besselJ ((l : ℝ) + 1 / 2) r
  rw [show (l : ℝ) + 1 / 2 - 1 = l - 1 / 2 by ring,
    show (l : ℝ) + 1 / 2 + 1 = l + 3 / 2 by ring] at h
  rw [jTilde, rpow_three_halves_eq_mul_sqrt hr.le, ← add_div, ← mul_div_assoc,
    show (2 * (l : ℝ) + 1) * besselJ (l + 1 / 2) r =
      r * (besselJ (l - 1 / 2) r + besselJ (l + 3 / 2) r) by linear_combination h,
    mul_div_mul_left _ _ hr.ne']

/-- **Equation (6.3) and LeanPDE's azimuthal boundary function.** For `r > 0` the left side of
(6.3) is `√(2r/π) (l j_l(r) - r j_{l+1}(r))`, so the two have the same positive zeros. -/
theorem lhs63_eq_azimuthalBoundaryJ (l : ℕ) {r : ℝ} (hr : 0 < r) :
    lhs63 l r = √(2 * r / π) * azimuthalBoundaryJ l r := by
  rw [lhs63, (hasDerivAt_besselJ _ hr).deriv, show (l : ℝ) + 1 / 2 + 1 = l + 3 / 2 by ring,
    besselJ_add_half l hr.le, besselJ_add_three_halves l hr.le, azimuthalBoundaryJ]
  field_simp
  ring

/-- **Equation (6.4) and LeanPDE's meridional boundary function.** For `r > 0` the left side of
(6.4) is `-√(2/π)` times `((l-1)(2l+1) - r²) r j_l(r) + (r² - l(l-1)(l+2)) j_{l+1}(r)`, so the two
have the same positive zeros. -/
theorem lhs64_eq_meridionalBoundaryJ (l : ℕ) {r : ℝ} (hr : 0 < r) :
    lhs64 l r = -(√(2 / π) * meridionalBoundaryJ l r) := by
  have hs := (Real.sqrt_pos.mpr hr).ne'
  rw [lhs64, (hasDerivAt_jTilde l hr).deriv, jTilde, besselJ_add_half l hr.le,
    besselJ_add_three_halves l hr.le, rpow_three_halves_eq_mul_sqrt hr.le, meridionalBoundaryJ,
    show 2 * r / π = 2 / π * r by ring, Real.sqrt_mul (by positivity)]
  field_simp
  ring

/-- For `r > 0`, (6.3) holds at `r` exactly when LeanPDE's azimuthal boundary function vanishes. -/
theorem lhs63_eq_zero_iff (l : ℕ) {r : ℝ} (hr : 0 < r) :
    lhs63 l r = 0 ↔ boundaryFunction .azimuthal l r = 0 := by
  rw [lhs63_eq_azimuthalBoundaryJ l hr, boundaryFunction_azimuthal_eq_zero_iff hr, mul_eq_zero,
    or_iff_right]
  positivity

/-- For `r > 0`, (6.4) holds at `r` exactly when LeanPDE's meridional boundary function
vanishes. -/
theorem lhs64_eq_zero_iff (l : ℕ) {r : ℝ} (hr : 0 < r) :
    lhs64 l r = 0 ↔ boundaryFunction .meridional l r = 0 := by
  rw [lhs64_eq_meridionalBoundaryJ l hr, boundaryFunction_meridional_eq_zero_iff hr, neg_eq_zero,
    mul_eq_zero, or_iff_right]
  positivity

end NavierStokes.Nonuniqueness.Exact.Ball
