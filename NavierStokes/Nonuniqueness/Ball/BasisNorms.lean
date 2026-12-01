/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.ApproximateEigenfunctions
public import NavierStokes.Nonuniqueness.Ball.AzimuthalNorm
public import NavierStokes.Nonuniqueness.Ball.MeridionalNorm

/-!
# The mass matrix of the even and odd ball bases

For the family `k` and the degree `l ≥ 1`, every root `α` of the boundary function in a rational
interval `[αlo, αhi]` with `αlo > 0` gives a basis function whose squared norm on `B(0, 32)` lies
in the computable rational interval `basisNormEnclosure k l αlo αhi`
(`integral_ball_norm_sq_besselBasis_mem`); the closed forms need one or two spherical Bessel
values. The first odd coordinate is the zero mode, of norm `4π · 32³ / 3`
(`integral_ball_norm_sq_oddBasisFunction_zero`). Basis functions at distinct roots are
orthogonal (`integral_inner_besselBasis_eq_zero`), so these are all the entries of the mass
matrix.

The stored roots of `bessel_zeros.mat` are accurate to about `10⁻¹³` (the first meridional root
of degree two lies `1.4e-13` above its stored value), so root intervals need at least this width;
with intervals of half-width `10⁻¹²` all 1257 even enclosures have relative half-width below
`10⁻⁸`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open MeasureTheory Set Metric Real
open CAS.Continuum PDE.Fluid.Stokes.Ball
open scoped RealInnerProductSpace

/-- The enclosure of the squared norm of the basis function of family `k` and degree `l` for roots
in `[αlo, αhi]`. -/
def basisNormEnclosure : ModeKind → ℕ → ℚ → ℚ → RationalInterval
  | .meridional, l, αlo, αhi => meridionalNormEnclosure l αlo αhi
  | .azimuthal, l, αlo, αhi => azimuthalNormClosedForm l αlo αhi

/-- The squared norm of a basis function at a root in a rational interval of positive numbers. -/
theorem integral_ball_norm_sq_besselBasis_mem {k : ModeKind} {l : ℕ} (hl : 1 ≤ l)
    {αlo αhi : ℚ} (hlo : 0 < αlo) {α : ℝ} (hα : α ∈ Icc (αlo : ℝ) αhi)
    (hroot : boundaryFunction k l α = 0) :
    (basisNormEnclosure k l αlo αhi).MemReal
      (∫ x in ball (0 : ℝ^3) 32, ⟪besselBasis 32 k l α x, besselBasis 32 k l α x⟫) := by
  cases k with
  | meridional => exact integral_ball_norm_sq_meridional_mem hl hlo hα hroot
  | azimuthal => exact integral_ball_norm_sq_azimuthal_mem_closedForm l hlo hα hroot

/-- The first odd basis function at the zero root is `e_z`, of squared norm `4π · 32³ / 3`. -/
theorem integral_ball_norm_sq_oddBasisFunction_zero :
    ∫ x in ball (0 : ℝ^3) 32, ⟪oddBasisFunction 0 0 x, oddBasisFunction 0 0 x⟫ =
      4 * π * 32 ^ 3 / 3 := by
  rw [oddBasisFunction_zero]
  exact integral_ball_norm_sq_zeroMode (by norm_num)

end NavierStokes.Nonuniqueness.Ball
