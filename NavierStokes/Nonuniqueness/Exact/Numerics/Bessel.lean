/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Ball.BesselEigenpairs
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.SphericalBessel.DerivativeBounds
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.SphericalBessel.CellEvaluation
public import Upstream.PDEAtlas.Analysis.Scalar.Powers.ThreeHalves
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Legendre.ZonalBernstein
import CAS.Numerics.Tactic

/-!
# Section 7.5 of Hou, Wang and Yang: bounds for the Bessel basis

## Motivation

Section 7.5 of arXiv:2509.25116v3 (pp. 68-70) bounds every derivative of the basis functions
`ψ^Y_{ml}` and `ψ^Z_{ml}` of Lemma 4, so that the quadrature and interpolation estimates of
Sections 7.2 to 7.4 apply to the finite-rank fields. Are the printed bounds of the radial factors
`U^Z`, `U^Y`, `U^X` and of the modes theorems, with the printed constants?

## The idea

For `r > 0` the factor `J_{l+1/2}(α r)/√r` is `√α · √(2/π) j_l(α r)`, a smooth function on the
line whose `k`-th derivative is at most `√2 α^(k+1/2)/√(π(2k+1)(2l+1))`. This is the bound of
`U^Z`. The recursion `(2l+1) J_{l+1/2}(x)/x = J_{l-1/2}(x) + J_{l+3/2}(x)` turns the Bessel parts
of `U^Y` and `U^X` into combinations of `j_{l-1}(α r)` and `j_{l+1}(α r)` with the common factor
`√(2/π) α^(3/2) B_{ml}/(2l+1)`. Each of the two terms is bounded by its own constant
`1/√((2k+1)(2(l∓1)+1))`. The power `r^(l-1)` is bounded by its falling factorial. The angular
factors obey `|S_l⁽ᵏ⁾| ≤ lᵏ`, a mode is a product of a radial and an angular factor in each frame
component, and a finite-rank field is a finite sum of modes.

## Main results

The statement map of Section 7.5, in the order of the paper.

* p. 68, the display of `ψ^Y`, `ψ^Z`, `U^Y`, `U^X`, `U^Z`, `A_{ml}`, `B_{ml}`: the frame
  components are `isWeakEigen_meridional`, `isWeakEigen_azimuthal` of the module
  `Ball.BesselEigenpairs`; `B_{ml}` is `coeffB`; `coeffA_eq_besselJ`, `psiYRadial_eq_besselJ`,
  `psiYPolar_eq_besselJ`, `psiZProfile_eq_besselJ` (all `l ≥ 1`, all `α > 0`, `r > 0`) are the
  printed formulas.
* p. 68, the plane-wave expansion: `PDE.Analysis.SpecialFunctions.hasSum_exp_legendre`. p. 69,
  the integral of `e^{izt} P_l`, (7.3) and the bound after it:
  `integral_exp_mul_legendre`, `besselJ_add_half_div_sqrt_eq_integral`,
  `abs_iteratedDeriv_besselJ_add_half_div_sqrt_le` of the module `IntegralRepresentation`.
* p. 69, the bound of `U^Z`: `abs_iteratedDeriv_psiZProfile_le` (all `l`, `k`, all `α > 0`,
  `r > 0`).
* p. 69, the recursion: `two_mul_add_one_mul_besselJ_div_rpow` (all `l`, all `r > 0`).
* p. 69, the rewritten `U^Y`, `U^X`: `psiYRadial_eq_recurrence`, `psiYPolar_eq_recurrence`, and
  in spherical Bessel functions `psiYRadial_eq_regular`, `psiYPolar_eq_regular`,
  `psiZProfile_eq_regular`.
* p. 69, the bounds of `U^Y`, `U^X`: `abs_iteratedDeriv_psiYRadial_le`,
  `abs_iteratedDeriv_psiYPolar_le` (the sharp form, with `2l+1` in the denominator, all `l ≥ 1`,
  `k`, all `α > 0`, `0 < r ≤ ρ`), and the printed form with `√(2l+1)` as the corollaries
  `abs_iteratedDeriv_psiYRadial_le_printed`, `abs_iteratedDeriv_psiYPolar_le_printed`.
* p. 69, `‖dᵏS_l/dθᵏ‖∞ ≤ lᵏ`: `abs_iteratedDeriv_zonalHarmonic_le`, with
  `abs_iteratedDeriv_zonalHarmonicDeriv_le` for `S_l'`.
* p. 69, the bounds of the modes: `psiY_mixed_bound`, `psiZ_mixed_bound` (all orders, all
  points). p. 70, the bound of `ψ^{Q,i}`: `psiQ_mixed_bound` (all finite families of modes, all
  `r > 0`).
* p. 70, the endpoint enclosure and the bound of `J''_{l+1/2}`:
  `abs_besselJ_add_half_sub_linearInterpolant_le` and `abs_iteratedDeriv_two_besselJ_add_half_le`
  of the module `Bessel.ChordEnclosure`.
* Not printed: values of `j_l` at the nodes of a cell from one centre, by the Taylor polynomial
  at the centre with the derivatives from the ladder
  (`PDE.Analysis.SpecialFunctions.abs_sphericalBesselJ_sub_le_of_cellCheck`, all centres,
  degrees and orders), and the fixed-point form on natural numbers for many nodes
  (`abs_sphericalBesselCellNat_sub_le`). `sphericalBesselJ_two_cell_value` and
  `sphericalBesselJ_two_cell_fixed` (one example each): the kernel runs the two programs at the
  centre `3` and gives `j_2(13/4)` to `2 · 10⁻¹¹` and to `3 · 10⁻⁹`.

## Relations

The radial factors are `psiYRadial`, `psiYPolar`, `psiZProfile` with `coeffA`, `coeffB`, `jTilde`
of `NavierStokes.Nonuniqueness.Exact.Ball`. The bounds are
`abs_iteratedDeriv_sqrt_mul_sphericalBesselJ_comp_mul_le_rpow` and
`abs_iteratedDeriv_sphericalBesselJ_add_monomial_le` of `SphericalBessel.DerivativeBounds`, which
rest on `abs_iteratedDeriv_sphericalBesselJ_le_one_div_sqrt` of `IntegralRepresentation`. The
recursion is `two_mul_add_one_mul_jTilde` of `Ball.BoundaryEquations`, and in spherical Bessel
functions `mul_sphericalBesselJ_add_sphericalBesselJ` of LeanPDE. The mode bounds use
`abs_iteratedDeriv_iteratedDeriv_mul_le` and `abs_iteratedDeriv_iteratedDeriv_sum_mul_le` of
`Calculus.SeparatedDerivativeBounds`. The authors' code has the sharp bounds in `Ur_bound`
(`src/My_Bessel.jl`, lines 592-614) and derives them in `docs/technical_notes/bessel_basis.md`,
Section 6.4.

## What stays open

* The printed bounds of `U^Y` and `U^X` (p. 69) have `√(π(2k+1)(2l+1))` in the denominator. The
  recursion divides by `2l+1`, so the bound that the printed derivation gives has
  `√(π(2k+1)) (2l+1)`. The printed bounds are true and larger by the factor `√(2l+1)` in the
  Bessel part. Both are proved here; the certificates should use the sharp one, as the code does.
* The norms of p. 69 are taken on `[0, 1]`. The statements here hold at every `r > 0`, with the
  power `r^(l-1)` bounded on `0 < r ≤ ρ` for a radius `ρ` of one's choice (`ρ = 1` in the paper,
  `ρ = 1.1` in the code). At `r = 0` the printed formulas are `0/0`; the regular forms
  `psiYRadial_eq_regular`, `psiYPolar_eq_regular`, `psiZProfile_eq_regular` extend the factors to
  the line, and the bounds of `SphericalBessel.DerivativeBounds` hold for these extensions at
  every real `r` with `|r| ≤ ρ`. The code evaluates the extensions on padded grids.
* The mode bounds are bounds of the three frame components, added. Derivatives of the frame
  vectors do not enter, as in the paper.
* The numbers `M^i_{kml}` are hypotheses in the mode bounds, as on p. 69.
-/

@[expose] public section

open Real PDE.Analysis PDE.Analysis.SpecialFunctions PDE.Fluid.Stokes.Ball
open NavierStokes.Nonuniqueness.Exact.Ball

namespace NavierStokes.Nonuniqueness.Exact.Numerics

/-! ### The radial factors as printed on p. 68 -/

/-- **`A_{ml}` of Section 7.5** (v3, p. 68):
`A_{ml} = -((α^Y_{ml})² - (l-1)(l+2)) J_{l+1/2}(α^Y_{ml}) / (α^Y_{ml})^(3/2)`. This is `coeffA` of
Lemma 4 with `j̃_l(α) = J_{l+1/2}(α)/α^(3/2)` written out. `B_{ml}` is `coeffB` as it stands. -/
theorem coeffA_eq_besselJ (l : ℕ) (α : ℝ) :
    coeffA l α = -(α ^ 2 - (l - 1) * (l + 2)) * besselJ (l + 1 / 2) α / α ^ (3 / 2 : ℝ) := by
  rw [coeffA, jTilde]
  ring

/-- **`U^Y_{ml}` of Section 7.5** (v3, p. 68): for `α > 0` and `r > 0`,
`U^Y_{ml}(r) = B_{ml} J_{l+1/2}(α r)/r^(3/2) + l A_{ml} r^(l-1)`. This is the radial factor
`psiYRadial` of Lemma 4, where the Bessel term is written `α^(3/2) B_{ml} j̃_l(α r)`; the two
agree because `(α r)^(3/2) = α^(3/2) r^(3/2)`. -/
theorem psiYRadial_eq_besselJ (l : ℕ) {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    psiYRadial l α r = coeffB l α * besselJ (l + 1 / 2) (α * r) / r ^ (3 / 2 : ℝ) +
      l * coeffA l α * r ^ (l - 1) := by
  rw [psiYRadial, jTilde, Real.mul_rpow hα.le hr.le, mul_div_assoc',
    mul_assoc (α ^ (3 / 2 : ℝ)), mul_div_mul_left _ _ (Real.rpow_pos_of_pos hα _).ne']

/-- **`U^X_{ml}` of Section 7.5** (v3, p. 68): for `l ≥ 1`, `α > 0` and `r > 0`,
`U^X_{ml}(r) = (B_{ml}/(μ_l √r)) (α J_{l-1/2}(α r) - l J_{l+1/2}(α r)/r) + A_{ml} r^(l-1)` with
`μ_l = l(l+1)`. This is the factor `psiYPolar` of Lemma 4. Both sides are written in spherical
Bessel functions, the left side by `psiYPolar_eq` and the right side by
`J_{ν}(x) = √(2x/π) j(x)`, and compared. -/
theorem psiYPolar_eq_besselJ {l : ℕ} (hl : 1 ≤ l) {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    psiYPolar l α r = coeffB l α / (l * (l + 1) * √r) *
        (α * besselJ (l - 1 / 2) (α * r) - l * besselJ (l + 1 / 2) (α * r) / r) +
      coeffA l α * r ^ (l - 1) := by
  have hx := mul_pos hα hr
  have hα0 := hα.ne'
  have hr0 := hr.ne'
  have hsα := (Real.sqrt_pos.mpr hα).ne'
  have hsr := (Real.sqrt_pos.mpr hr).ne'
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hl)
  rw [psiYPolar_eq hl hα hr, ← coeffA_eq l hα, besselJ_natCast_sub_half hl hx.le,
    besselJ_add_half l hx.le, coeffB, besselBasisCoefficientB, rpow_three_halves_eq_mul_sqrt hα.le,
    show 2 * (α * r) / π = 2 / π * α * r by ring, Real.sqrt_mul (by positivity) r,
    Real.sqrt_mul (by positivity) α]
  field

/-- **`U^Z_{ml}` of Section 7.5** (v3, p. 68): `U^Z_{ml}(r) = J_{l+1/2}(α r)/√r`. This is the
definition of `psiZProfile`. -/
theorem psiZProfile_eq_besselJ (l : ℕ) (α r : ℝ) :
    psiZProfile l α r = besselJ (l + 1 / 2) (α * r) / √r :=
  rfl

/-! ### The recursion of p. 69 and the regular forms of the radial factors -/

/-- **The recursion of Section 7.5** (v3, p. 69): for `r > 0`,
`(2l+1) J_{l+1/2}(r)/r^(3/2) = J_{l-1/2}(r)/r^(1/2) + J_{l+3/2}(r)/r^(1/2)`. This is
`two_mul_add_one_mul_jTilde` of the module `Ball.BoundaryEquations` with `j̃_l` and `√r` written
out, the case `ν = l + 1/2` of `Real.two_mul_self_mul_besselJ`. It holds for `l = 0` as well. -/
theorem two_mul_add_one_mul_besselJ_div_rpow (l : ℕ) {r : ℝ} (hr : 0 < r) :
    (2 * l + 1) * (besselJ (l + 1 / 2) r / r ^ (3 / 2 : ℝ)) =
      besselJ (l - 1 / 2) r / r ^ (1 / 2 : ℝ) + besselJ (l + 3 / 2) r / r ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow]
  exact two_mul_add_one_mul_jTilde l hr

/-- The recursion for `j̃_l` in spherical Bessel functions: for `x > 0`,
`j̃_{m+1}(x) = √(2/π) (j_m(x) + j_{m+2}(x)) / (2m+3)`. It is `j̃_l = √(2/π) j_l/x` and the
three-term recurrence `x (j_m + j_{m+2}) = (2m+3) j_{m+1}`. -/
theorem jTilde_succ_eq (m : ℕ) {x : ℝ} (hx : 0 < x) :
    jTilde (m + 1) x =
      √(2 / π) / (2 * m + 3) * (sphericalBesselJ m x + sphericalBesselJ (m + 2) x) := by
  have hx0 := hx.ne'
  have hJ : sphericalBesselJ (m + 1) x =
      x * (sphericalBesselJ m x + sphericalBesselJ (m + 2) x) / (2 * m + 3) := by
    rw [mul_sphericalBesselJ_add_sphericalBesselJ m x, mul_div_cancel_left₀ _ (by positivity)]
  rw [jTilde_eq (m + 1) hx, hJ]
  field

/-- The combination `x j̃_l'(x) + 2 j̃_l(x)` of the factor `U^X` in spherical Bessel functions:
for `x > 0`, `x j̃_{m+1}'(x) + 2 j̃_{m+1}(x) = √(2/π) ((m+2) j_m(x) - (m+1) j_{m+2}(x)) / (2m+3)`.
Differentiating `x j̃_l(x) = √(2/π) j_l(x)` gives `x j̃_l' + j̃_l = √(2/π) j_l'`, and `j_l'` and
`j̃_l` are combinations of `j_{l-1}` and `j_{l+1}`. -/
theorem mul_deriv_jTilde_succ_add (m : ℕ) {x : ℝ} (hx : 0 < x) :
    x * deriv (jTilde (m + 1)) x + 2 * jTilde (m + 1) x =
      √(2 / π) / (2 * m + 3) *
        ((m + 2) * sphericalBesselJ m x - (m + 1) * sphericalBesselJ (m + 2) x) := by
  -- near `x`, `y j̃(y) = √(2/π) j(y)`
  have hmul : (fun y ↦ y * jTilde (m + 1) y) =ᶠ[nhds x]
      fun y ↦ √(2 / π) * sphericalBesselJ (m + 1) y := by
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [jTilde_eq (m + 1) hy, mul_div_assoc', mul_div_cancel_left₀ _ hy.ne']
  -- the two derivatives of this function at `x`
  have h1 := (hasDerivAt_id' x).fun_mul
    (hasDerivAt_jTilde (m + 1) hx).differentiableAt.hasDerivAt
  have h2 := ((hasDerivAt_sphericalBesselJ_succ m x).const_mul
    (√(2 / π))).congr_of_eventuallyEq hmul
  have h := h1.unique h2
  rw [jTilde_succ_eq m hx] at h ⊢
  linear_combination h

/-- **The rewritten `U^Y_{ml}` of p. 69, in spherical Bessel functions.** For `l ≥ 1`, `α > 0`
and `r > 0`,

`U^Y_{ml}(r) = c (j_{l-1}(α r) + j_{l+1}(α r)) + l A_{ml} r^(l-1)`,
`c = √(2/π) α^(3/2) B_{ml}/(2l+1)`.

The right side is a smooth function of `r` on the whole line: the regular extension of the
factor. It is the display of p. 69 with `J_{ν}(α r)/√r = √(2α/π) j(α r)`. The proof is the
definition of `psiYRadial` and `jTilde_succ_eq`. -/
theorem psiYRadial_eq_regular {l : ℕ} (hl : 1 ≤ l) {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    psiYRadial l α r =
      √(2 / π) * (α ^ (3 / 2 : ℝ) * coeffB l α) / (2 * l + 1) *
          sphericalBesselJ (l - 1) (α * r) +
        √(2 / π) * (α ^ (3 / 2 : ℝ) * coeffB l α) / (2 * l + 1) *
          sphericalBesselJ (l + 1) (α * r) +
        l * coeffA l α * r ^ (l - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
  rw [psiYRadial, jTilde_succ_eq m (mul_pos hα hr), Nat.add_sub_cancel,
    show m + 1 + 1 = m + 2 by omega]
  push_cast
  ring

/-- **The rewritten `U^X_{ml}` of p. 69, in spherical Bessel functions.** For `l ≥ 1`, `α > 0`
and `r > 0`,

`U^X_{ml}(r) = c ((l+1) j_{l-1}(α r) - l j_{l+1}(α r)) + A_{ml} r^(l-1)`,
`c = √(2/π) α^(3/2) B_{ml}/(μ_l (2l+1))`, `μ_l = l(l+1)`.

The right side is a smooth function of `r` on the whole line. The proof is the definition of
`psiYPolar` and `mul_deriv_jTilde_succ_add`. -/
theorem psiYPolar_eq_regular {l : ℕ} (hl : 1 ≤ l) {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    psiYPolar l α r =
      √(2 / π) * (α ^ (3 / 2 : ℝ) * coeffB l α) / (l * (l + 1) * (2 * l + 1)) * (l + 1) *
          sphericalBesselJ (l - 1) (α * r) +
        -(√(2 / π) * (α ^ (3 / 2 : ℝ) * coeffB l α) / (l * (l + 1) * (2 * l + 1)) * l) *
          sphericalBesselJ (l + 1) (α * r) +
        coeffA l α * r ^ (l - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
  rw [psiYPolar, mul_comm r α, mul_deriv_jTilde_succ_add m (mul_pos hα hr), Nat.add_sub_cancel,
    show m + 1 + 1 = m + 2 by omega,
    ← div_div (√(2 / π) * (α ^ (3 / 2 : ℝ) * coeffB (m + 1) α))]
  push_cast
  ring

/-- **`U^Z_{ml}` in spherical Bessel functions.** For `α > 0` and `r > 0`,
`U^Z_{ml}(r) = √α · √(2/π) j_l(α r)`. The factor `√α` comes from `√(α r) = √α √r`. -/
theorem psiZProfile_eq_regular (l : ℕ) {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    psiZProfile l α r = √α * (√(2 / π) * sphericalBesselJ l (α * r)) := by
  rw [psiZProfile_eq l hα hr, show 2 * α / π = α * (2 / π) by ring, Real.sqrt_mul hα.le,
    mul_assoc]

/-- **The rewritten `U^Y_{ml}` of Section 7.5** (v3, p. 69, the first display after the
recursion): for `l ≥ 1`, `α > 0` and `r > 0`,
`U^Y_{ml}(r) = (α B_{ml}/((2l+1) √r)) (J_{l-1/2}(α r) + J_{l+3/2}(α r)) + l A_{ml} r^(l-1)`. It is
`psiYRadial_eq_regular` with `J_{ν}(x) = √(2x/π) j(x)`. -/
theorem psiYRadial_eq_recurrence {l : ℕ} (hl : 1 ≤ l) {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    psiYRadial l α r = α * coeffB l α / ((2 * l + 1) * √r) *
        (besselJ (l - 1 / 2) (α * r) + besselJ (l + 3 / 2) (α * r)) +
      l * coeffA l α * r ^ (l - 1) := by
  have hx := mul_pos hα hr
  have hsr := (Real.sqrt_pos.mpr hr).ne'
  rw [psiYRadial_eq_regular hl hα hr, besselJ_natCast_sub_half hl hx.le,
    besselJ_add_three_halves l hx.le, rpow_three_halves_eq_mul_sqrt hα.le,
    show 2 * (α * r) / π = 2 / π * α * r by ring, Real.sqrt_mul (by positivity) r,
    Real.sqrt_mul (by positivity) α]
  field

/-- **The rewritten `U^X_{ml}` of Section 7.5** (v3, p. 69, the second display after the
recursion): for `l ≥ 1`, `α > 0` and `r > 0`,
`U^X_{ml}(r) = (B_{ml} α/(μ_l √r)) ((l+1)/(2l+1) J_{l-1/2}(α r) - l/(2l+1) J_{l+3/2}(α r)) +
A_{ml} r^(l-1)`. It is `psiYPolar_eq_regular` with `J_{ν}(x) = √(2x/π) j(x)`. -/
theorem psiYPolar_eq_recurrence {l : ℕ} (hl : 1 ≤ l) {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    psiYPolar l α r = coeffB l α * α / (l * (l + 1) * √r) *
        ((l + 1) / (2 * l + 1) * besselJ (l - 1 / 2) (α * r) -
          l / (2 * l + 1) * besselJ (l + 3 / 2) (α * r)) +
      coeffA l α * r ^ (l - 1) := by
  have hx := mul_pos hα hr
  have hsr := (Real.sqrt_pos.mpr hr).ne'
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hl)
  rw [psiYPolar_eq_regular hl hα hr, besselJ_natCast_sub_half hl hx.le,
    besselJ_add_three_halves l hx.le, rpow_three_halves_eq_mul_sqrt hα.le,
    show 2 * (α * r) / π = 2 / π * α * r by ring, Real.sqrt_mul (by positivity) r,
    Real.sqrt_mul (by positivity) α]
  field

/-! ### The radial factors are smooth for `r > 0` -/

/-- For `l ≥ 1`, `α > 0` and `r > 0` the factor `U^Y_{ml}` is smooth at `r`: near `r` it is its
regular form. -/
theorem contDiffAt_psiYRadial {l : ℕ} (hl : 1 ≤ l) {α r : ℝ} (hα : 0 < α) (hr : 0 < r)
    {n : WithTop ℕ∞} : ContDiffAt ℝ n (psiYRadial l α) r := by
  refine (contDiff_sphericalBesselJ_add_monomial (l - 1) (l + 1) (l - 1)
    (√(2 / π) * (α ^ (3 / 2 : ℝ) * coeffB l α) / (2 * l + 1))
    (√(2 / π) * (α ^ (3 / 2 : ℝ) * coeffB l α) / (2 * l + 1)) (l * coeffA l α)
    α).contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hr] with s hs using psiYRadial_eq_regular hl hα hs

/-- For `l ≥ 1`, `α > 0` and `r > 0` the factor `U^X_{ml}` is smooth at `r`: near `r` it is its
regular form. -/
theorem contDiffAt_psiYPolar {l : ℕ} (hl : 1 ≤ l) {α r : ℝ} (hα : 0 < α) (hr : 0 < r)
    {n : WithTop ℕ∞} : ContDiffAt ℝ n (psiYPolar l α) r := by
  refine (contDiff_sphericalBesselJ_add_monomial (l - 1) (l + 1) (l - 1)
    (√(2 / π) * (α ^ (3 / 2 : ℝ) * coeffB l α) / (l * (l + 1) * (2 * l + 1)) * (l + 1))
    (-(√(2 / π) * (α ^ (3 / 2 : ℝ) * coeffB l α) / (l * (l + 1) * (2 * l + 1)) * l))
    (coeffA l α) α).contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hr] with s hs using psiYPolar_eq_regular hl hα hs

/-- For `α > 0` and `r > 0` the factor `U^Z_{ml}` is smooth at `r`: near `r` it is
`√α · √(2/π) j_l(α r)`. -/
theorem contDiffAt_psiZProfile (l : ℕ) {α r : ℝ} (hα : 0 < α) (hr : 0 < r) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (psiZProfile l α) r := by
  have h : ContDiff ℝ n (fun s ↦ √α * (√(2 / π) * sphericalBesselJ l (α * s))) :=
    contDiff_const.mul (contDiff_const.mul
      ((contDiff_sphericalBesselJ l).fun_comp (contDiff_const.mul contDiff_fun_id)))
  refine h.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hr] with s hs using psiZProfile_eq_regular l hα hs

/-! ### The bounds of the radial factors (p. 69) -/

/-- **The bound of `U^Z_{ml}`** (v3, p. 69):
`‖dᵏ/drᵏ U^Z_{ml}‖_{L^∞([0,1])} ≤ √2 (α^Z_{ml})^(k+1/2) / √(π(2k+1)(2l+1))`. Here it is proved at
every `r > 0`, for every `α > 0`, every degree `l` and every order `k`. For `r > 0` the factor is
`√α · √(2/π) j_l(α r)`, and each derivative of `j_l(α r)` brings down a factor `α`. -/
theorem abs_iteratedDeriv_psiZProfile_le (l k : ℕ) {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    |iteratedDeriv k (psiZProfile l α) r| ≤
      √2 * α ^ ((k : ℝ) + 1 / 2) / √(π * ((2 * k + 1) * (2 * l + 1))) := by
  have h := Set.EqOn.iteratedDeriv_of_isOpen (f := psiZProfile l α)
    (g := fun s ↦ √α * (√(2 / π) * sphericalBesselJ l (α * s))) (s := Set.Ioi 0)
    (fun s hs ↦ psiZProfile_eq_regular l hα hs) isOpen_Ioi k hr
  rw [h]
  exact abs_iteratedDeriv_sqrt_mul_sphericalBesselJ_comp_mul_le_rpow l k hα.le r

/-- The constant of the Bessel part of `U^Y` and `U^X`, in the form that the chain rule gives
and in the printed form: `αᵏ/√(2k+1) · √(2/π) α^(3/2) b/d = √2 α^(3/2+k) b/√(π(2k+1))/d`. -/
private theorem bessel_const_eq {α : ℝ} (hα : 0 < α) (k : ℕ) (b d : ℝ) :
    α ^ k / √(2 * k + 1) * (√(2 / π) * (α ^ (3 / 2 : ℝ) * b) / d) =
      √2 * α ^ (3 / 2 + (k : ℝ)) * b / √(π * (2 * k + 1)) / d := by
  rw [Real.rpow_add hα, Real.rpow_natCast, Real.sqrt_mul Real.pi_pos.le,
    Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- The absolute value of the coefficient `√(2/π) α^(3/2) b/d` of the Bessel part, for `α > 0`
and `d > 0`. -/
private theorem abs_sqrt_mul_rpow_mul_div {α : ℝ} (hα : 0 < α) (b : ℝ) {d : ℝ} (hd : 0 < d) :
    |√(2 / π) * (α ^ (3 / 2 : ℝ) * b) / d| = √(2 / π) * (α ^ (3 / 2 : ℝ) * |b|) / d := by
  rw [abs_div, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_pos (Real.rpow_pos_of_pos hα _), abs_of_pos hd]

/-- `X/√(p a)/d ≤ X/√(p (a d))` for `X ≥ 0`, `p a ≥ 0` and `d ≥ 1`: the factor `1/d` is at most
`1/√d`. This is the step from the sharp bound of `U^Y` to the printed one, with `d = 2l+1`. -/
private theorem div_sqrt_div_le {X p a d : ℝ} (hX : 0 ≤ X) (hpa : 0 ≤ p * a) (hd : 1 ≤ d) :
    X / √(p * a) / d ≤ X / √(p * (a * d)) := by
  rw [← mul_assoc p a d, Real.sqrt_mul hpa d, ← div_div X]
  exact div_le_div_of_nonneg_left (div_nonneg hX (Real.sqrt_nonneg _))
    (Real.sqrt_pos.mpr (zero_lt_one.trans_le hd)) (Real.sqrt_le_self_iff.mpr (Or.inr hd))

/-- `X/√(p a)/(μ d) ≤ X/(√(p (a d)) μ)` for `X ≥ 0`, `p a ≥ 0`, `d ≥ 1` and `μ ≥ 0`: the step
from the sharp bound of `U^X` to the printed one, with `d = 2l+1` and `μ = l(l+1)`. -/
private theorem div_sqrt_div_mul_le {X p a d μ : ℝ} (hX : 0 ≤ X) (hpa : 0 ≤ p * a)
    (hd : 1 ≤ d) (hμ : 0 ≤ μ) : X / √(p * a) / (μ * d) ≤ X / (√(p * (a * d)) * μ) := by
  rw [← div_div (X / √(p * a)) μ d, div_right_comm (X / √(p * a)) μ d,
    ← div_div X (√(p * (a * d))) μ]
  exact div_le_div_of_nonneg_right (div_sqrt_div_le hX hpa hd) hμ

/-- **The bound of `U^Y_{ml}`, sharp form** (v3, p. 69; the authors' `Ur_bound`). For `l ≥ 1`,
`α > 0`, every order `k` and `0 < r ≤ ρ`,

`|∂_r^k U^Y_{ml}(r)| ≤ √2 α^(3/2+k) |B_{ml}| / (√(π(2k+1)) (2l+1)) · (1/√(2l-1) + 1/√(2l+3))
+ l |A_{ml}| (l-1)(l-2)⋯(l-k) ρ^(l-1-k)`.

The last term is `l |A_{ml}| ‖∂_r^k r^(l-1)‖` on `[0, ρ]`; it vanishes for `k ≥ l`. The paper
takes `ρ = 1` and prints `√(π(2k+1)(2l+1))` in the first denominator, which is the weaker bound
`abs_iteratedDeriv_psiYRadial_le_printed`. The recursion divides by `2l+1` and each of the two
terms `j_{l∓1}(α r)` has its own constant `1/√((2k+1)(2(l∓1)+1))`, which gives this bound. The
code uses it, with `ρ = 1.1` and the larger power `1.1^(l-k)`. The proof is
`abs_iteratedDeriv_sphericalBesselJ_add_monomial_le` for the regular form of the factor. -/
theorem abs_iteratedDeriv_psiYRadial_le {l : ℕ} (hl : 1 ≤ l) (k : ℕ) {α r ρ : ℝ} (hα : 0 < α)
    (hr : 0 < r) (hrρ : r ≤ ρ) :
    |iteratedDeriv k (psiYRadial l α) r| ≤
      √2 * α ^ (3 / 2 + (k : ℝ)) * |coeffB l α| / √(π * (2 * k + 1)) / (2 * l + 1) *
          (1 / √(2 * l - 1) + 1 / √(2 * l + 3)) +
        l * |coeffA l α| * ((l - 1).descFactorial k * ρ ^ (l - 1 - k)) := by
  have hd : (0 : ℝ) < 2 * l + 1 := by positivity
  have e1 : (2 * ((l - 1 : ℕ) : ℝ) + 1) = 2 * l - 1 := by
    rw [Nat.cast_sub hl, Nat.cast_one]
    ring
  have e2 : (2 * ((l + 1 : ℕ) : ℝ) + 1) = 2 * l + 3 := by
    push_cast
    ring
  -- near `r` the factor is its regular form
  have hreg := Set.EqOn.iteratedDeriv_of_isOpen (f := psiYRadial l α)
    (g := fun s ↦ √(2 / π) * (α ^ (3 / 2 : ℝ) * coeffB l α) / (2 * l + 1) *
        sphericalBesselJ (l - 1) (α * s) +
      √(2 / π) * (α ^ (3 / 2 : ℝ) * coeffB l α) / (2 * l + 1) *
        sphericalBesselJ (l + 1) (α * s) +
      l * coeffA l α * s ^ (l - 1)) (s := Set.Ioi 0)
    (fun s hs ↦ psiYRadial_eq_regular hl hα hs) isOpen_Ioi k hr
  -- the bound of the regular form
  have h := abs_iteratedDeriv_sphericalBesselJ_add_monomial_le k (l - 1) (l + 1) (l - 1)
    (√(2 / π) * (α ^ (3 / 2 : ℝ) * coeffB l α) / (2 * l + 1))
    (√(2 / π) * (α ^ (3 / 2 : ℝ) * coeffB l α) / (2 * l + 1)) (l * coeffA l α) α
    (x := r) (ρ := ρ) ((abs_of_pos hr).le.trans hrρ)
  rw [abs_of_pos hα, abs_sqrt_mul_rpow_mul_div hα _ hd, abs_mul, Nat.abs_cast, e1, e2] at h
  rw [hreg, ← bessel_const_eq hα k]
  refine h.trans_eq ?_
  ring

/-- **The bound of `U^Y_{ml}` as printed** (v3, p. 69). For `l ≥ 1`, `α > 0`, every order `k` and
`0 < r ≤ ρ`,

`|∂_r^k U^Y_{ml}(r)| ≤ √2 α^(3/2+k) |B_{ml}| / √(π(2k+1)(2l+1)) · (1/√(2l-1) + 1/√(2l+3))
+ l |A_{ml}| ‖∂_r^k r^(l-1)‖`,

with `‖∂_r^k r^(l-1)‖ = (l-1)⋯(l-k) ρ^(l-1-k)` on `[0, ρ]` (the paper takes `ρ = 1`). It follows
from the sharp form `abs_iteratedDeriv_psiYRadial_le`, because `1/(2l+1) ≤ 1/√(2l+1)`. -/
theorem abs_iteratedDeriv_psiYRadial_le_printed {l : ℕ} (hl : 1 ≤ l) (k : ℕ) {α r ρ : ℝ}
    (hα : 0 < α) (hr : 0 < r) (hrρ : r ≤ ρ) :
    |iteratedDeriv k (psiYRadial l α) r| ≤
      √2 * α ^ (3 / 2 + (k : ℝ)) * |coeffB l α| / √(π * ((2 * k + 1) * (2 * l + 1))) *
          (1 / √(2 * l - 1) + 1 / √(2 * l + 3)) +
        l * |coeffA l α| * ((l - 1).descFactorial k * ρ ^ (l - 1 - k)) := by
  have hd1 : (1 : ℝ) ≤ 2 * l + 1 := by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  refine (abs_iteratedDeriv_psiYRadial_le hl k hα hr hrρ).trans (add_le_add ?_ le_rfl)
  exact mul_le_mul_of_nonneg_right
    (div_sqrt_div_le (by positivity) (by positivity) hd1) (by positivity)

/-- **The bound of `U^X_{ml}`, sharp form** (v3, p. 69; the authors' `Ur_bound`). For `l ≥ 1`,
`α > 0`, every order `k` and `0 < r ≤ ρ`,

`|∂_r^k U^X_{ml}(r)| ≤ √2 α^(3/2+k) |B_{ml}| / (√(π(2k+1)) μ_l (2l+1)) ·
((l+1)/√(2l-1) + l/√(2l+3)) + |A_{ml}| (l-1)(l-2)⋯(l-k) ρ^(l-1-k)`, `μ_l = l(l+1)`.

The paper takes `ρ = 1` and prints `√(π(2k+1)(2l+1)) μ_l` in the first denominator, the weaker
bound `abs_iteratedDeriv_psiYPolar_le_printed`. The proof is
`abs_iteratedDeriv_sphericalBesselJ_add_monomial_le` for the regular form of the factor. -/
theorem abs_iteratedDeriv_psiYPolar_le {l : ℕ} (hl : 1 ≤ l) (k : ℕ) {α r ρ : ℝ} (hα : 0 < α)
    (hr : 0 < r) (hrρ : r ≤ ρ) :
    |iteratedDeriv k (psiYPolar l α) r| ≤
      √2 * α ^ (3 / 2 + (k : ℝ)) * |coeffB l α| / √(π * (2 * k + 1)) /
            (l * (l + 1) * (2 * l + 1)) * ((l + 1) / √(2 * l - 1) + l / √(2 * l + 3)) +
        |coeffA l α| * ((l - 1).descFactorial k * ρ ^ (l - 1 - k)) := by
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hl)
  have hl1 : (0 : ℝ) < l + 1 := by positivity
  have hd : (0 : ℝ) < l * (l + 1) * (2 * l + 1) := mul_pos (mul_pos hl0 hl1) (by positivity)
  have e1 : (2 * ((l - 1 : ℕ) : ℝ) + 1) = 2 * l - 1 := by
    rw [Nat.cast_sub hl, Nat.cast_one]
    ring
  have e2 : (2 * ((l + 1 : ℕ) : ℝ) + 1) = 2 * l + 3 := by
    push_cast
    ring
  -- near `r` the factor is its regular form
  have hreg := Set.EqOn.iteratedDeriv_of_isOpen (f := psiYPolar l α)
    (g := fun s ↦ √(2 / π) * (α ^ (3 / 2 : ℝ) * coeffB l α) / (l * (l + 1) * (2 * l + 1)) *
        (l + 1) * sphericalBesselJ (l - 1) (α * s) +
      -(√(2 / π) * (α ^ (3 / 2 : ℝ) * coeffB l α) / (l * (l + 1) * (2 * l + 1)) * l) *
        sphericalBesselJ (l + 1) (α * s) +
      coeffA l α * s ^ (l - 1)) (s := Set.Ioi 0)
    (fun s hs ↦ psiYPolar_eq_regular hl hα hs) isOpen_Ioi k hr
  -- the bound of the regular form
  have h := abs_iteratedDeriv_sphericalBesselJ_add_monomial_le k (l - 1) (l + 1) (l - 1)
    (√(2 / π) * (α ^ (3 / 2 : ℝ) * coeffB l α) / (l * (l + 1) * (2 * l + 1)) * (l + 1))
    (-(√(2 / π) * (α ^ (3 / 2 : ℝ) * coeffB l α) / (l * (l + 1) * (2 * l + 1)) * l))
    (coeffA l α) α (x := r) (ρ := ρ) ((abs_of_pos hr).le.trans hrρ)
  rw [abs_of_pos hα, abs_neg, abs_mul, abs_mul, abs_sqrt_mul_rpow_mul_div hα _ hd,
    abs_of_pos hl1, Nat.abs_cast, e1, e2] at h
  rw [hreg, ← bessel_const_eq hα k]
  refine h.trans_eq ?_
  ring

/-- **The bound of `U^X_{ml}` as printed** (v3, p. 69). For `l ≥ 1`, `α > 0`, every order `k` and
`0 < r ≤ ρ`,

`|∂_r^k U^X_{ml}(r)| ≤ √2 α^(3/2+k) |B_{ml}| / (√(π(2k+1)(2l+1)) μ_l) ·
((l+1)/√(2l-1) + l/√(2l+3)) + |A_{ml}| ‖∂_r^k r^(l-1)‖`, `μ_l = l(l+1)`,

with `‖∂_r^k r^(l-1)‖ = (l-1)⋯(l-k) ρ^(l-1-k)` on `[0, ρ]`. It follows from the sharp form
`abs_iteratedDeriv_psiYPolar_le`, because `1/(2l+1) ≤ 1/√(2l+1)`. -/
theorem abs_iteratedDeriv_psiYPolar_le_printed {l : ℕ} (hl : 1 ≤ l) (k : ℕ) {α r ρ : ℝ}
    (hα : 0 < α) (hr : 0 < r) (hrρ : r ≤ ρ) :
    |iteratedDeriv k (psiYPolar l α) r| ≤
      √2 * α ^ (3 / 2 + (k : ℝ)) * |coeffB l α| /
            (√(π * ((2 * k + 1) * (2 * l + 1))) * (l * (l + 1))) *
          ((l + 1) / √(2 * l - 1) + l / √(2 * l + 3)) +
        |coeffA l α| * ((l - 1).descFactorial k * ρ ^ (l - 1 - k)) := by
  have hd1 : (1 : ℝ) ≤ 2 * l + 1 := by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  refine (abs_iteratedDeriv_psiYPolar_le hl k hα hr hrρ).trans (add_le_add ?_ le_rfl)
  exact mul_le_mul_of_nonneg_right
    (div_sqrt_div_mul_le (by positivity) (by positivity) hd1 (by positivity)) (by positivity)

/-! ### The bounds of the modes (p. 69) and of the finite-rank fields (p. 70) -/

/-- **The bound of the mode `ψ^Y_{ml}`** (v3, p. 69, last display, first half):
`‖∂_r^j ∂_θ^k ψ^Y_{ml}‖_{L^∞} ≤ lᵏ M^Y_{jml} + l^(k+1) M^X_{jml}`.

The mode has the frame components `(U^Y(r) S_l(θ), U^X(r) S_l'(θ), 0)` along `e_r`, `e_θ`, `e_φ`
(`isWeakEigen_meridional`). Let `M^Y`, `M^X` bound the `j`-th derivatives of `U^Y`, `U^X` at `r`.
Then the mixed derivatives of the first two components are at most `lᵏ M^Y` and `l^(k+1) M^X`, and
the third vanishes. The left side here is the sum of the absolute values of the components, which is
what the sum on the right of the display bounds. It dominates each component and the Euclidean
length of the triple. The proof is the product rule for separate variables with
`|S_l⁽ᵏ⁾| ≤ lᵏ` and `|(S_l')⁽ᵏ⁾| ≤ l^(k+1)`. No hypothesis on `l`, `α`, `r` is needed. -/
theorem psiY_mixed_bound (l j k : ℕ) (α r θ : ℝ) {MY MX : ℝ}
    (hMY : |iteratedDeriv j (psiYRadial l α) r| ≤ MY)
    (hMX : |iteratedDeriv j (psiYPolar l α) r| ≤ MX) :
    |iteratedDeriv j
          (fun s ↦ iteratedDeriv k (fun t ↦ psiYRadial l α s * zonalHarmonic l t) θ) r| +
        |iteratedDeriv j
          (fun s ↦ iteratedDeriv k (fun t ↦ psiYPolar l α s * zonalHarmonicDeriv l t) θ) r| ≤
      (l : ℝ) ^ k * MY + (l : ℝ) ^ (k + 1) * MX := by
  have h1 := abs_iteratedDeriv_iteratedDeriv_mul_le hMY (abs_iteratedDeriv_zonalHarmonic_le l k θ)
  have h2 := abs_iteratedDeriv_iteratedDeriv_mul_le hMX
    (abs_iteratedDeriv_zonalHarmonicDeriv_le l k θ)
  refine (add_le_add h1 h2).trans_eq ?_
  ring

/-- **The bound of the mode `ψ^Z_{ml}`** (v3, p. 69, last display, second half):
`‖∂_r^j ∂_θ^k ψ^Z_{ml}‖_{L^∞} ≤ l^(k+1) M^Z_{jml}`.

The mode has the frame components `(0, 0, U^Z(r) S_l'(θ))` (`isWeakEigen_azimuthal`). If `M^Z`
bounds the `j`-th derivative of `U^Z` at `r`, the mixed derivative of the third component is at most
`l^(k+1) M^Z`. -/
theorem psiZ_mixed_bound (l j k : ℕ) (α r θ : ℝ) {MZ : ℝ}
    (hMZ : |iteratedDeriv j (psiZProfile l α) r| ≤ MZ) :
    |iteratedDeriv j
        (fun s ↦ iteratedDeriv k (fun t ↦ psiZProfile l α s * zonalHarmonicDeriv l t) θ) r| ≤
      (l : ℝ) ^ (k + 1) * MZ := by
  exact (abs_iteratedDeriv_iteratedDeriv_mul_le hMZ
    (abs_iteratedDeriv_zonalHarmonicDeriv_le l k θ)).trans_eq (mul_comm _ _)

/-- **The bound of the finite-rank field `ψ^{Q,i}`** (v3, p. 70, first two displays). Let
`ψ^{Q,i} = ∑ κ^{i,Y}_{ml} ψ^Y_{ml} + ∑ κ^{i,Z}_{ml} ψ^Z_{ml}` be a finite sum of modes: the index
`p ∈ sY` runs over the `Y` modes, with coefficient `cY p`, degree `lY p ≥ 1` and root `aY p > 0`,
and `q ∈ sZ` over the `Z` modes, with `cZ q`, `lZ q` and `aZ q > 0`. Then at every `r > 0` and
every `θ`,

`‖∂_r^j ∂_θ^k ψ^{Q,i}‖ ≤ ∑ |κ^{i,Y}_{ml}| (lᵏ M^Y_{jml} + l^(k+1) M^X_{jml})
+ ∑ |κ^{i,Z}_{ml}| l^(k+1) M^Z_{jml}`,

where `M^Y`, `M^X`, `M^Z` bound the `j`-th derivatives of the radial factors at `r`. The field
has the frame components `∑ κ U^Y S_l`, `∑ κ U^X S_l'`, `∑ κ U^Z S_l'`, and the left side is the
sum of the absolute values of their mixed derivatives, as in `psiY_mixed_bound`. The sums are
differentiated term by term, which uses that the radial factors are smooth at `r > 0`, and the
triangle inequality gives the bound. -/
theorem psiQ_mixed_bound {ιY ιZ : Type*} (sY : Finset ιY) (sZ : Finset ιZ) (cY : ιY → ℝ)
    (lY : ιY → ℕ) (aY : ιY → ℝ) (cZ : ιZ → ℝ) (lZ : ιZ → ℕ) (aZ : ιZ → ℝ) (j k : ℕ) {r : ℝ}
    (θ : ℝ) (hr : 0 < r) (hY : ∀ p ∈ sY, 1 ≤ lY p ∧ 0 < aY p) (hZ : ∀ q ∈ sZ, 0 < aZ q)
    {MY MX : ιY → ℝ} {MZ : ιZ → ℝ}
    (hMY : ∀ p ∈ sY, |iteratedDeriv j (psiYRadial (lY p) (aY p)) r| ≤ MY p)
    (hMX : ∀ p ∈ sY, |iteratedDeriv j (psiYPolar (lY p) (aY p)) r| ≤ MX p)
    (hMZ : ∀ q ∈ sZ, |iteratedDeriv j (psiZProfile (lZ q) (aZ q)) r| ≤ MZ q) :
    |iteratedDeriv j (fun s ↦ iteratedDeriv k (fun t ↦
          ∑ p ∈ sY, cY p * (psiYRadial (lY p) (aY p) s * zonalHarmonic (lY p) t)) θ) r| +
        |iteratedDeriv j (fun s ↦ iteratedDeriv k (fun t ↦
          ∑ p ∈ sY, cY p * (psiYPolar (lY p) (aY p) s * zonalHarmonicDeriv (lY p) t)) θ) r| +
        |iteratedDeriv j (fun s ↦ iteratedDeriv k (fun t ↦
          ∑ q ∈ sZ, cZ q * (psiZProfile (lZ q) (aZ q) s * zonalHarmonicDeriv (lZ q) t)) θ) r| ≤
      ∑ p ∈ sY, |cY p| * ((lY p : ℝ) ^ k * MY p + (lY p : ℝ) ^ (k + 1) * MX p) +
        ∑ q ∈ sZ, |cZ q| * ((lZ q : ℝ) ^ (k + 1) * MZ q) := by
  -- the component along `e_r`
  have h1 := abs_iteratedDeriv_iteratedDeriv_sum_mul_le sY cY
    (fun p ↦ psiYRadial (lY p) (aY p)) (fun p ↦ zonalHarmonic (lY p)) (j := j) (k := k)
    (r := r) (θ := θ) (M := MY) (N := fun p ↦ (lY p : ℝ) ^ k)
    (fun p hp ↦ contDiffAt_psiYRadial (hY p hp).1 (hY p hp).2 hr)
    (fun p _ ↦ (contDiff_zonalHarmonic (lY p)).contDiffAt) hMY
    (fun p _ ↦ abs_iteratedDeriv_zonalHarmonic_le (lY p) k θ)
  -- the component along `e_θ`
  have h2 := abs_iteratedDeriv_iteratedDeriv_sum_mul_le sY cY
    (fun p ↦ psiYPolar (lY p) (aY p)) (fun p ↦ zonalHarmonicDeriv (lY p)) (j := j) (k := k)
    (r := r) (θ := θ) (M := MX) (N := fun p ↦ (lY p : ℝ) ^ (k + 1))
    (fun p hp ↦ contDiffAt_psiYPolar (hY p hp).1 (hY p hp).2 hr)
    (fun p _ ↦ (contDiff_zonalHarmonicDeriv (lY p)).contDiffAt) hMX
    (fun p _ ↦ abs_iteratedDeriv_zonalHarmonicDeriv_le (lY p) k θ)
  -- the component along `e_φ`
  have h3 := abs_iteratedDeriv_iteratedDeriv_sum_mul_le sZ cZ
    (fun q ↦ psiZProfile (lZ q) (aZ q)) (fun q ↦ zonalHarmonicDeriv (lZ q)) (j := j) (k := k)
    (r := r) (θ := θ) (M := MZ) (N := fun q ↦ (lZ q : ℝ) ^ (k + 1))
    (fun q hq ↦ contDiffAt_psiZProfile (lZ q) (hZ q hq) hr)
    (fun q _ ↦ (contDiff_zonalHarmonicDeriv (lZ q)).contDiffAt) hMZ
    (fun q _ ↦ abs_iteratedDeriv_zonalHarmonicDeriv_le (lZ q) k θ)
  refine add_le_add ((add_le_add h1 h2).trans_eq ?_) (h3.trans_eq ?_)
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  · exact Finset.sum_congr rfl fun q _ ↦ by ring

/-! ### A point value by the cell program -/

/-- **A value of `j_2` by the cell program** (one example; not a statement of the paper).
`|j_2(13/4) - 0.306191790162| ≤ 2 · 10⁻¹¹`. The kernel evaluates the enclosures of
`j_0(3), …, j_11(3)`, the table of the ladder up to the order `8` and one Taylor sum at
`h = 1/4`; the remainder is `(1/4)⁹/9!`. The same two checks give the values at any list of
nodes of the cell `[2, 4]` and for every degree `l ≤ 3`. -/
theorem sphericalBesselJ_two_cell_value :
    |sphericalBesselJ 2 (13 / 4) - 306191790162 / 10 ^ 12| ≤ 2 / 10 ^ 11 := by
  have h := abs_sphericalBesselJ_sub_le_of_cellCheck (N := 12) (l := 2) (d := 8) (a := 3)
    (ε := 1 / 10 ^ 30) (δ := 2 / 10 ^ 11)
    (nodes := [((1 : ℚ) / 4, (306191790162 : ℚ) / 10 ^ 12)]) (by norm_num)
    (by cega) (by cega)
    (p := ((1 : ℚ) / 4, (306191790162 : ℚ) / 10 ^ 12)) (by simp)
  have e1 : ((3 : ℚ) : ℝ) + ((((1 : ℚ) / 4, (306191790162 : ℚ) / 10 ^ 12) : ℚ × ℚ).1 : ℝ) =
      13 / 4 := by norm_num
  have e2 : ((((1 : ℚ) / 4, (306191790162 : ℚ) / 10 ^ 12) : ℚ × ℚ).2 : ℝ) =
      306191790162 / 10 ^ 12 := by norm_num
  have e3 : (((2 : ℚ) / 10 ^ 11 : ℚ) : ℝ) = 2 / 10 ^ 11 := by norm_num
  rw [e1, e2, e3] at h
  exact h

/-- **The same value in fixed point** (one example; not a statement of the paper). The cell
program on natural numbers at the centre `3`, with the nodes `3 ± i/64`, the order `8` and the
scale `2⁸⁰`, gives the integer `370163160881075233490558` at `i = 16`, and
`|370163160881075233490558/2⁸⁰ - j_2(13/4)| ≤ 3 · 10⁻⁹`. The floors of the coefficients cost
`9 · 64⁸/2⁸⁰` and the remainder is `(1/4)⁹/9!`. The kernel evaluates the enclosures at the
centre and the integer. -/
theorem sphericalBesselJ_two_cell_fixed :
    |(370163160881075233490558 : ℝ) / 2 ^ 80 - sphericalBesselJ 2 (13 / 4)| ≤ 3 / 10 ^ 9 := by
  have hval : sphericalBesselCellNat
      (sphericalBesselLadderTable (sphericalBesselCentreValues 12 3) 8) 2 8 80 64 false 16 =
      370163160881075233490558 := by cega
  have h := abs_sphericalBesselCellNat_sub_le (N := 12) (l := 2) (d := 8) (s := 80) (m := 64)
    (a := 3) (ε := 1 / 10 ^ 30) (by norm_num) (by norm_num) (by cega) false
    (i := 16) (by norm_num)
  rw [hval] at h
  norm_num [Nat.factorial] at h ⊢
  exact h.trans (by norm_num)

end NavierStokes.Nonuniqueness.Exact.Numerics
