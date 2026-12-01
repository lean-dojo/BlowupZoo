/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Ball.BesselEigenpairs

/-!
# Appendix E: the eigenfunctions of the ball in the printed radial form

## Motivation

Appendix E of Hou, Wang and Yang (arXiv:2509.25116v3, pp. 74-77) proves Lemma 4 by separating
variables: the eigenvalue problem (E.1) becomes the radial system (E.2), (E.3), the profiles
`u^Y_l`, `u^X_l`, `u^Z_l` are written with `j̃_l(r) = J_{l+1/2}(r) / r^(3/2)`, and the boundary
conditions (E.5) to (E.7) give the equations (6.3) and (6.4) of the eigenvalues. Do the printed
profiles solve the printed equations, and do the printed boundary conditions give exactly (6.3)
and (6.4)?

## The idea

The functions `j̃_l` have two ladders, `j̃_l' = ((l - 1) / r) j̃_l - j̃_{l+1}` and
`j̃_{l+1}' = j̃_l - ((l + 3) / r) j̃_{l+1}`, from the two recurrences of `J_ν`. So the functions
`p(r) j̃_l(k r) + q(r) j̃_{l+1}(k r) + c(r)` are closed under differentiation, and every
derivative of `u^Y_l`, `u^X_l` and `u^Z_l` is such a function with explicit `p`, `q`, `c`. Each
printed equation is then an identity between rational functions of `r`, `k`, `l` and the two
values `j̃_l(k r)`, `j̃_{l+1}(k r)`.

The two boundary conditions of `(u^Y_l, u^X_l)` are linear in `(A_l, B_l)`, and the determinant
of this system is the left side of (6.4) divided by `μ_l`. So nonzero coefficients exist exactly
at the roots of (6.4), and the printed `A_l`, `B_l` solve the system.

## Main results

All of them hold for every degree `l ≥ 1` (for `u^Z_l`: every `l`), every `k > 0` and every
`r > 0` (scope: all).

* `hasDerivAt_jTilde'`, `hasDerivAt_jTilde_succ`, `hasDerivAt_profile`: the two ladders of
  `j̃_l`.
* `uY`, `uX`: the profiles of Step 3 for any coefficients; `psiYRadial_eq_uY`,
  `psiYPolar_eq_uX`: the profiles of the Summary are these with `B_l = α^(3/2) B_{ml}`.
* `radial_laplace_pow`: the pressure `r^l` of Step 2.
* `eq_E_2_Y`, `eq_E_2_X`, `eq_E_2_Z`: the three equations of (E.2).
* `radial_divergence_eq_zero`: the divergence-free condition (E.3).
* `eq_zero_of_eq_E_3_degree_zero`: for `l = 0`, (E.3) forces `u^Y_0 = 0` for a profile that is
  bounded near `0`.
* `uY_reduced_eq`: (E.4), with the particular and the homogeneous solution.
* `uY_boundary_eq`, `deriv_uX_one`, `mul_deriv_uX_one_of_eq_E_5`: the boundary conditions of Step 3.
* `meridional_boundary_eq`, `exists_boundary_iff_lhs64`: (E.6) is (6.4), and nonzero `(A_l, B_l)`
  exist exactly at its roots.
* `azimuthal_boundary_eq`: (E.7) is (6.3).
* `mode_strong_eigen`: the strong form (E.1) with its boundary condition, for the modes at a root.

## Relations

`jTilde`, `lhs63`, `lhs64` are those of `BoundaryEquations`, and `psiYRadial`, `psiYPolar`,
`psiZProfile`, `IsRoot` those of `BesselEigenpairs`, where the components of PDEAtlas's
`besselBasis` are proved to be these profiles (`besselBasis_meridional_point_eq`,
`besselBasis_azimuthal_point_eq`). The ladders are `hasDerivAt_jTilde` and
`Real.hasDerivAt_besselJ_sub_one`. `mode_strong_eigen` is `mode_stokes_eigen`,
`mode_divergence_eq_zero` and `mode_boundary` of PDEAtlas, which works in Cartesian coordinates with
solid harmonics.

The order of inference differs from the paper. The paper goes from the variational problem to
(E.1) (Step 1), expands in vector spherical harmonics (Step 2) and solves the radial system. In
Lean the explicit modes are shown to solve (E.1), hence the weak problem (`isWeakEigen_meridional`,
`isWeakEigen_azimuthal`), and that there are no other eigenfunctions comes from the completeness of
the modes (`exists_isRoot_of_eigen`, `exists_maxmin_eigenpairs`). The radial statements of this
module are the printed computations of Steps 2, 3 and 5.

## What stays open

* That the radial system (E.2), (E.3) is the eigenvalue problem (E.1) for a field written in
  vector spherical harmonics ((5.11) to (5.14)) is not stated in this form: the link between
  the profiles and the eigenvalue problem goes through the components of `besselBasis`.
* Step 4 is not in this module: `isWeakEigen_zeroMode` proves that `e_z` is an eigenfunction of
  eigenvalue `0`, and `ae_eq_smul_zeroMode_of_sector_eigen_zero` (module `MaxMin`) that there is
  no other.
* The regularity at `r = 0` is not part of the radial statements, which are for `r > 0`.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3): Appendix E, (E.1) to (E.7) and the
  Summary, pp. 74-77.
-/

@[expose] public noncomputable section

open Real PDE.Analysis PDE.Analysis.SpecialFunctions PDE.Fluid.Stokes.Ball
open PDE (partialDeriv laplacian divergence)

namespace NavierStokes.Nonuniqueness.Exact.Ball

/-! ### The calculus of `j̃_l` -/

/-- `j̃_{l+1}(r) = J_{l+3/2}(r) / r^(3/2)`. -/
theorem jTilde_succ (l : ℕ) (r : ℝ) :
    jTilde (l + 1) r = besselJ (l + 3 / 2) r / r ^ (3 / 2 : ℝ) := by
  rw [jTilde, Nat.cast_add, Nat.cast_one, show (l : ℝ) + 1 + 1 / 2 = l + 3 / 2 by ring]

/-- The derivative of `j̃_l` in the profiles themselves: `j̃_l' = ((l - 1) / r) j̃_l - j̃_{l+1}`. -/
theorem hasDerivAt_jTilde' (l : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (jTilde l) ((l - 1) / r * jTilde l r - jTilde (l + 1) r) r := by
  refine (hasDerivAt_jTilde l hr).congr_deriv ?_
  rw [jTilde_succ, jTilde]
  ring

/-- `j̃_l'(r) = ((l - 1) / r) j̃_l(r) - j̃_{l+1}(r)` for `r > 0`. -/
theorem deriv_jTilde (l : ℕ) {r : ℝ} (hr : 0 < r) :
    deriv (jTilde l) r = (l - 1) / r * jTilde l r - jTilde (l + 1) r :=
  (hasDerivAt_jTilde' l hr).deriv

/-- The derivative of `j̃_{l+1}`, lowering form: `j̃_{l+1}' = j̃_l - ((l + 3) / r) j̃_{l+1}`. -/
theorem hasDerivAt_jTilde_succ (l : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (jTilde (l + 1)) (jTilde l r - (l + 3) / r * jTilde (l + 1) r) r := by
  have hJ := hasDerivAt_besselJ_sub_one ((l : ℝ) + 3 / 2) hr
  rw [show (l : ℝ) + 3 / 2 - 1 = l + 1 / 2 by ring] at hJ
  have hfun : jTilde (l + 1) = fun y ↦ besselJ (l + 3 / 2) y / y ^ (3 / 2 : ℝ) :=
    funext fun y ↦ jTilde_succ l y
  rw [hfun]
  refine (hJ.div (hasDerivAt_rpow_three_halves hr) (Real.rpow_pos_of_pos hr _).ne').congr_deriv ?_
  beta_reduce
  rw [jTilde]
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 < s ∧ r = s ^ 2 :=
    ⟨√r, Real.sqrt_pos.mpr hr, (Real.sq_sqrt hr.le).symm⟩
  rw [rpow_three_halves_eq_mul_sqrt hr.le, Real.sqrt_sq hs.le]
  generalize besselJ (l + 1 / 2) (s ^ 2) = a
  generalize besselJ (l + 3 / 2) (s ^ 2) = b
  field_simp
  ring

variable {k r : ℝ}

/-- The derivative of `s ↦ j̃_l(k s)` at `r`, for `k, r > 0`:
`((l - 1) / r) j̃_l(k r) - k j̃_{l+1}(k r)`. -/
theorem hasDerivAt_jTilde_mul (l : ℕ) (hk : 0 < k) (hr : 0 < r) :
    HasDerivAt (fun s ↦ jTilde l (k * s))
      ((l - 1) / r * jTilde l (k * r) - k * jTilde (l + 1) (k * r)) r := by
  have h := (hasDerivAt_jTilde' l (mul_pos hk hr)).comp r ((hasDerivAt_id r).const_mul k)
  refine h.congr_deriv ?_
  have hk' := hk.ne'
  have hr' := hr.ne'
  generalize jTilde l (k * r) = a
  generalize jTilde (l + 1) (k * r) = b
  field_simp

/-- The derivative of `s ↦ j̃_{l+1}(k s)` at `r`, for `k, r > 0`:
`k j̃_l(k r) - ((l + 3) / r) j̃_{l+1}(k r)`. -/
theorem hasDerivAt_jTilde_succ_mul (l : ℕ) (hk : 0 < k) (hr : 0 < r) :
    HasDerivAt (fun s ↦ jTilde (l + 1) (k * s))
      (k * jTilde l (k * r) - (l + 3) / r * jTilde (l + 1) (k * r)) r := by
  have h := (hasDerivAt_jTilde_succ l (mul_pos hk hr)).comp r ((hasDerivAt_id r).const_mul k)
  refine h.congr_deriv ?_
  have hk' := hk.ne'
  have hr' := hr.ne'
  generalize jTilde l (k * r) = a
  generalize jTilde (l + 1) (k * r) = b
  field_simp

/-- The derivative of `p j̃_l(k ·) + q j̃_{l+1}(k ·) + c` for differentiable coefficients: the
two ladders close the family of such functions under differentiation. -/
theorem hasDerivAt_profile (l : ℕ) (hk : 0 < k) (hr : 0 < r) {p q c : ℝ → ℝ} {p' q' c' : ℝ}
    (hp : HasDerivAt p p' r) (hq : HasDerivAt q q' r) (hc : HasDerivAt c c' r) :
    HasDerivAt (fun s ↦ p s * jTilde l (k * s) + q s * jTilde (l + 1) (k * s) + c s)
      ((p' + p r * ((l - 1) / r) + q r * k) * jTilde l (k * r) +
        (q' - p r * k - q r * ((l + 3) / r)) * jTilde (l + 1) (k * r) + c') r := by
  refine (((hp.mul (hasDerivAt_jTilde_mul l hk hr)).add
    (hq.mul (hasDerivAt_jTilde_succ_mul l hk hr))).add hc).congr_deriv ?_
  ring

/-- The derivative of the monomial `s ^ n / s ^ j` at `r ≠ 0` is `(n - j) r ^ n / r ^ (j + 1)`. -/
theorem hasDerivAt_pow_div_pow (n j : ℕ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ s ^ n / s ^ j) (((n : ℝ) - j) * (r ^ n / r ^ (j + 1))) r := by
  refine ((hasDerivAt_pow n r).div (hasDerivAt_pow j r) (pow_ne_zero j hr)).congr_deriv ?_
  rcases n with _ | n <;> rcases j with _ | j
  · simp
  · simp only [pow_zero, Nat.cast_zero, zero_mul, one_mul, Nat.add_sub_cancel, Nat.cast_add,
      Nat.cast_one, zero_sub]
    field_simp
    ring
  · simp only [pow_zero, Nat.cast_zero, mul_one, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
      zero_mul, mul_zero, sub_zero, zero_add, pow_one]
    field_simp
    ring
  · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp
    ring

/-! ### The radial profiles of Step 3 -/

/-- The solution of (E.4) of Step 3 (v3, p. 76), regular at `r = 0`:
`u^Y_l(r) = B_l j̃_l(k r) + l A_l r^(l-1)`. -/
def uY (l : ℕ) (k A B r : ℝ) : ℝ :=
  B * jTilde l (k * r) + l * A * r ^ (l - 1)

/-- The companion profile of Step 3 (v3, p. 76):
`u^X_l(r) = (B_l / μ_l) (r k j̃_l'(k r) + 2 j̃_l(k r)) + A_l r^(l-1)` with `μ_l = l (l + 1)`. -/
def uX (l : ℕ) (k A B r : ℝ) : ℝ :=
  B / (l * (l + 1)) * (r * k * deriv (jTilde l) (k * r) + 2 * jTilde l (k * r)) + A * r ^ (l - 1)

/-- The radial component of `ψ^Y_{ml}` in the Summary is `u^Y_l` with `A_l = A_{ml}` and
`B_l = α^(3/2) B_{ml}`: "The intermediate coefficient `B_l` above equals `(α^Y_{ml})^(3/2) B_{ml}`
in the following normalized notation" (v3, p. 77). -/
theorem psiYRadial_eq_uY (l : ℕ) (α r : ℝ) :
    psiYRadial l α r = uY l α (coeffA l α) (α ^ (3 / 2 : ℝ) * coeffB l α) r :=
  rfl

/-- The polar component of `ψ^Y_{ml}` in the Summary is `u^X_l` with `A_l = A_{ml}` and
`B_l = α^(3/2) B_{ml}`. -/
theorem psiYPolar_eq_uX (l : ℕ) (α r : ℝ) :
    psiYPolar l α r = uX l α (coeffA l α) (α ^ (3 / 2 : ℝ) * coeffB l α) r :=
  rfl

section Derivatives

variable (n : ℕ) (A B : ℝ)

/-- The derivative of `u^Y_{n+1}`. -/
private def dY (n : ℕ) (k A B s : ℝ) : ℝ :=
  B * n * (s ^ 0 / s ^ 1) * jTilde (n + 1) (k * s) + -(B * k) * jTilde (n + 1 + 1) (k * s) +
    (n + 1) * A * n * (s ^ n / s ^ 1)

/-- The second derivative of `u^Y_{n+1}`. -/
private def d2Y (n : ℕ) (k A B s : ℝ) : ℝ :=
  B * ((n * (n - 1) / s ^ 2 - k ^ 2) * jTilde (n + 1) (k * s) +
    4 * k / s * jTilde (n + 1 + 1) (k * s)) + (n + 1) * A * n * (n - 1) * (s ^ n / s ^ 2)

private theorem hasDerivAt_uY (hk : 0 < k) (hr : 0 < r) :
    HasDerivAt (uY (n + 1) k A B) (dY n k A B r) r := by
  have h := hasDerivAt_profile (n + 1) hk hr (hasDerivAt_const r B) (hasDerivAt_const r (0 : ℝ))
    ((hasDerivAt_pow_div_pow n 0 hr.ne').const_mul (((n : ℝ) + 1) * A))
  have hfun : uY (n + 1) k A B = fun s ↦ B * jTilde (n + 1) (k * s) +
      0 * jTilde (n + 1 + 1) (k * s) + ((n : ℝ) + 1) * A * (s ^ n / s ^ 0) := by
    funext s
    simp [uY]
  rw [hfun]
  refine h.congr_deriv ?_
  rw [dY]
  push_cast
  simp only [pow_zero, zero_add, pow_one]
  ring

private theorem hasDerivAt_dY (hk : 0 < k) (hr : 0 < r) :
    HasDerivAt (dY n k A B) (d2Y n k A B r) r := by
  have h := hasDerivAt_profile (n + 1) hk hr
    ((hasDerivAt_pow_div_pow 0 1 hr.ne').const_mul (B * n)) (hasDerivAt_const r (-(B * k)))
    ((hasDerivAt_pow_div_pow n 1 hr.ne').const_mul (((n : ℝ) + 1) * A * n))
  refine h.congr_deriv ?_
  rw [d2Y]
  have hr' := hr.ne'
  generalize jTilde (n + 1) (k * r) = a
  generalize jTilde (n + 1 + 1) (k * r) = b
  generalize r ^ n = P
  push_cast
  field_simp
  ring

private theorem deriv_uY (hk : 0 < k) (hr : 0 < r) :
    deriv (uY (n + 1) k A B) r = dY n k A B r :=
  (hasDerivAt_uY n A B hk hr).deriv

private theorem deriv_deriv_uY (hk : 0 < k) (hr : 0 < r) :
    deriv (deriv (uY (n + 1) k A B)) r = d2Y n k A B r := by
  have h : deriv (uY (n + 1) k A B) =ᶠ[nhds r] dY n k A B := by
    filter_upwards [lt_mem_nhds hr] with s hs
    exact deriv_uY n A B hk hs
  rw [h.deriv_eq]
  exact (hasDerivAt_dY n A B hk hr).deriv

/-- `u^X_{n+1}` with `j̃'` written by the ladder. -/
private def xX (n : ℕ) (k A B s : ℝ) : ℝ :=
  B / ((n + 1) * (n + 2)) * (n + 2) * jTilde (n + 1) (k * s) +
    -(B / ((n + 1) * (n + 2)) * k) * (s ^ 1 / s ^ 0) * jTilde (n + 1 + 1) (k * s) +
      A * (s ^ n / s ^ 0)

/-- The derivative of `u^X_{n+1}`. -/
private def dX (n : ℕ) (k A B s : ℝ) : ℝ :=
  (B / ((n + 1) * (n + 2)) * (n * (n + 2)) * (s ^ 0 / s ^ 1) +
      -(B / ((n + 1) * (n + 2)) * k ^ 2) * (s ^ 1 / s ^ 0)) * jTilde (n + 1) (k * s) +
    B / ((n + 1) * (n + 2)) * k * jTilde (n + 1 + 1) (k * s) + A * n * (s ^ n / s ^ 1)

/-- The second derivative of `u^X_{n+1}`. -/
private def d2X (n : ℕ) (k A B s : ℝ) : ℝ :=
  B / ((n + 1) * (n + 2)) * ((n * (n + 2) * (n - 1) / s ^ 2 - k ^ 2 * n) * jTilde (n + 1) (k * s) +
    (k ^ 3 * s - k * (n ^ 2 + 3 * n + 4) / s) * jTilde (n + 1 + 1) (k * s)) +
      A * n * (n - 1) * (s ^ n / s ^ 2)

private theorem uX_eq (hk : 0 < k) (hr : 0 < r) : uX (n + 1) k A B r = xX n k A B r := by
  rw [uX, xX, deriv_jTilde (n + 1) (mul_pos hk hr)]
  have hr' := hr.ne'
  have hk' := hk.ne'
  simp only [Nat.add_sub_cancel]
  generalize jTilde (n + 1) (k * r) = a
  generalize jTilde (n + 1 + 1) (k * r) = b
  generalize r ^ n = P
  push_cast
  field_simp
  ring

private theorem hasDerivAt_xX (hk : 0 < k) (hr : 0 < r) :
    HasDerivAt (xX n k A B) (dX n k A B r) r := by
  have h := hasDerivAt_profile (n + 1) hk hr
    (hasDerivAt_const r (B / (((n : ℝ) + 1) * (n + 2)) * (n + 2)))
    ((hasDerivAt_pow_div_pow 1 0 hr.ne').const_mul (-(B / (((n : ℝ) + 1) * (n + 2)) * k)))
    ((hasDerivAt_pow_div_pow n 0 hr.ne').const_mul A)
  refine h.congr_deriv ?_
  rw [dX]
  have hr' := hr.ne'
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
  generalize jTilde (n + 1) (k * r) = a
  generalize jTilde (n + 1 + 1) (k * r) = b
  generalize r ^ n = P
  push_cast
  field_simp
  ring

private theorem hasDerivAt_uX (hk : 0 < k) (hr : 0 < r) :
    HasDerivAt (uX (n + 1) k A B) (dX n k A B r) r := by
  refine (hasDerivAt_xX n A B hk hr).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hr] with s hs
  exact uX_eq n A B hk hs

private theorem hasDerivAt_dX (hk : 0 < k) (hr : 0 < r) :
    HasDerivAt (dX n k A B) (d2X n k A B r) r := by
  have h := hasDerivAt_profile (n + 1) hk hr
    (((hasDerivAt_pow_div_pow 0 1 hr.ne').const_mul
        (B / (((n : ℝ) + 1) * (n + 2)) * (n * (n + 2)))).add
      ((hasDerivAt_pow_div_pow 1 0 hr.ne').const_mul (-(B / (((n : ℝ) + 1) * (n + 2)) * k ^ 2))))
    (hasDerivAt_const r (B / (((n : ℝ) + 1) * (n + 2)) * k))
    ((hasDerivAt_pow_div_pow n 1 hr.ne').const_mul (A * n))
  refine h.congr_deriv ?_
  rw [d2X]
  simp only [Pi.add_apply]
  have hr' := hr.ne'
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
  generalize jTilde (n + 1) (k * r) = a
  generalize jTilde (n + 1 + 1) (k * r) = b
  generalize r ^ n = P
  push_cast
  field_simp
  ring

private theorem deriv_uX (hk : 0 < k) (hr : 0 < r) :
    deriv (uX (n + 1) k A B) r = dX n k A B r :=
  (hasDerivAt_uX n A B hk hr).deriv

private theorem deriv_deriv_uX (hk : 0 < k) (hr : 0 < r) :
    deriv (deriv (uX (n + 1) k A B)) r = d2X n k A B r := by
  have h : deriv (uX (n + 1) k A B) =ᶠ[nhds r] dX n k A B := by
    filter_upwards [lt_mem_nhds hr] with s hs
    exact deriv_uX n A B hk hs
  rw [h.deriv_eq]
  exact (hasDerivAt_dX n A B hk hr).deriv

end Derivatives

/-! ### Step 5: the profile of `ψ^Z` -/

section ZProfile

variable (l : ℕ)

/-- The derivative of `u^Z_l`. -/
private def dZ (l : ℕ) (k s : ℝ) : ℝ :=
  k ^ (3 / 2 : ℝ) * l * jTilde l (k * s) +
    -(k ^ (3 / 2 : ℝ) * k) * (s ^ 1 / s ^ 0) * jTilde (l + 1) (k * s) + 0

/-- The second derivative of `u^Z_l`. -/
private def d2Z (l : ℕ) (k s : ℝ) : ℝ :=
  k ^ (3 / 2 : ℝ) * ((l * (l - 1) / s - k ^ 2 * s) * jTilde l (k * s) +
    2 * k * jTilde (l + 1) (k * s))

/-- `u^Z_l(r) = J_{l+1/2}(k r) / √r = k^(3/2) r j̃_l(k r)` for `k, r > 0`. -/
theorem psiZProfile_eq_mul_jTilde (hk : 0 < k) (hr : 0 < r) :
    psiZProfile l k r = k ^ (3 / 2 : ℝ) * r * jTilde l (k * r) := by
  have hs := (Real.sqrt_pos.mpr hr).ne'
  have hκ := (Real.rpow_pos_of_pos hk (3 / 2)).ne'
  have hr' := hr.ne'
  rw [psiZProfile, jTilde, Real.mul_rpow hk.le hr.le, rpow_three_halves_eq_mul_sqrt hr.le]
  generalize besselJ (l + 1 / 2) (k * r) = J
  generalize k ^ (3 / 2 : ℝ) = κ at hκ ⊢
  field_simp

private theorem hasDerivAt_psiZProfile (hk : 0 < k) (hr : 0 < r) :
    HasDerivAt (psiZProfile l k) (dZ l k r) r := by
  have h := hasDerivAt_profile l hk hr
    ((hasDerivAt_pow_div_pow 1 0 hr.ne').const_mul (k ^ (3 / 2 : ℝ))) (hasDerivAt_const r (0 : ℝ))
    (hasDerivAt_const r (0 : ℝ))
  have h' : HasDerivAt (fun s ↦ k ^ (3 / 2 : ℝ) * (s ^ 1 / s ^ 0) * jTilde l (k * s) +
      0 * jTilde (l + 1) (k * s) + 0) (dZ l k r) r := by
    refine h.congr_deriv ?_
    rw [dZ]
    have hr' := hr.ne'
    generalize jTilde l (k * r) = a
    generalize jTilde (l + 1) (k * r) = b
    generalize k ^ (3 / 2 : ℝ) = κ
    push_cast
    field_simp
    ring
  refine h'.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hr] with s hs
  rw [psiZProfile_eq_mul_jTilde l hk hs]
  simp

private theorem hasDerivAt_dZ (hk : 0 < k) (hr : 0 < r) :
    HasDerivAt (dZ l k) (d2Z l k r) r := by
  have h := hasDerivAt_profile l hk hr (hasDerivAt_const r (k ^ (3 / 2 : ℝ) * l))
    ((hasDerivAt_pow_div_pow 1 0 hr.ne').const_mul (-(k ^ (3 / 2 : ℝ) * k)))
    (hasDerivAt_const r (0 : ℝ))
  refine h.congr_deriv ?_
  rw [d2Z]
  have hr' := hr.ne'
  generalize jTilde l (k * r) = a
  generalize jTilde (l + 1) (k * r) = b
  generalize k ^ (3 / 2 : ℝ) = κ
  push_cast
  field_simp
  ring

private theorem deriv_psiZProfile (hk : 0 < k) (hr : 0 < r) :
    deriv (psiZProfile l k) r = dZ l k r :=
  (hasDerivAt_psiZProfile l hk hr).deriv

private theorem deriv_deriv_psiZProfile (hk : 0 < k) (hr : 0 < r) :
    deriv (deriv (psiZProfile l k)) r = d2Z l k r := by
  have h : deriv (psiZProfile l k) =ᶠ[nhds r] dZ l k := by
    filter_upwards [lt_mem_nhds hr] with s hs
    exact deriv_psiZProfile l hk hs
  rw [h.deriv_eq]
  exact (hasDerivAt_dZ l hk hr).deriv

end ZProfile

/-! ### The equations (E.2) to (E.7) -/

variable {l : ℕ}

/-- **Step 2, the pressure** (v3, p. 75): `p_l(r) = r^l` solves `Δ_r p - (μ_l / r²) p = 0` with
`Δ_r p = p'' + (2 / r) p'` and `μ_l = l (l + 1)`. -/
theorem radial_laplace_pow (l : ℕ) (hr : 0 < r) :
    deriv (deriv fun s : ℝ ↦ s ^ l) r + 2 / r * deriv (fun s : ℝ ↦ s ^ l) r -
      l * (l + 1) / r ^ 2 * r ^ l = 0 := by
  have hfun : (fun s : ℝ ↦ s ^ l) = fun s ↦ s ^ l / s ^ 0 := by
    funext s
    simp
  have h1 (s : ℝ) (hs : 0 < s) : deriv (fun s : ℝ ↦ s ^ l) s = (l : ℝ) * (s ^ l / s ^ 1) := by
    rw [hfun, (hasDerivAt_pow_div_pow l 0 hs.ne').deriv]
    simp
  have h2 : deriv (deriv fun s : ℝ ↦ s ^ l) r = (l : ℝ) * (((l : ℝ) - 1) * (r ^ l / r ^ 2)) := by
    have h : deriv (fun s : ℝ ↦ s ^ l) =ᶠ[nhds r] fun s ↦ (l : ℝ) * (s ^ l / s ^ 1) := by
      filter_upwards [lt_mem_nhds hr] with s hs
      exact h1 s hs
    rw [h.deriv_eq, ((hasDerivAt_pow_div_pow l 1 hr.ne').const_mul (l : ℝ)).deriv]
    simp
  rw [h2, h1 r hr]
  have hr' := hr.ne'
  generalize r ^ l = P
  field_simp
  ring

/-- **(E.3)**, p. 75: the pair `(u^Y_l, u^X_l)` of Step 3 satisfies the divergence-free
condition `(u^Y_l)' + (2 / r) u^Y_l - (μ_l / r) u^X_l = 0`, for all `A_l`, `B_l`. -/
theorem radial_divergence_eq_zero (hl : 1 ≤ l) (hk : 0 < k) (hr : 0 < r) (A B : ℝ) :
    deriv (uY l k A B) r + 2 / r * uY l k A B r - l * (l + 1) / r * uX l k A B r = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hl
  rw [deriv_uY n A B hk hr, uX_eq n A B hk hr, dY, xX, uY]
  have hr' := hr.ne'
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
  simp only [Nat.add_sub_cancel]
  generalize jTilde (n + 1) (k * r) = a
  generalize jTilde (n + 1 + 1) (k * r) = b
  generalize r ^ n = P
  push_cast
  field_simp
  ring

/-- **(E.4)**, p. 76: `u^Y_l = B_l j̃_l(k r) + l A_l r^(l-1)` solves

`-u'' - (4 / r) u' + ((l (l + 1) - 2) / r²) u + l C_l r^(l-1) = λ u`

with `λ = k²` and `C_l = λ A_l`: the particular solution `l A_l r^(l-1)` and the homogeneous
solution `B_l j̃_l(k r)`, which comes from Bessel's equation. -/
theorem uY_reduced_eq (hl : 1 ≤ l) (hk : 0 < k) (hr : 0 < r) (A B : ℝ) :
    -deriv (deriv (uY l k A B)) r - 4 / r * deriv (uY l k A B) r +
        (l * (l + 1) - 2) / r ^ 2 * uY l k A B r + l * (k ^ 2 * A) * r ^ (l - 1) =
      k ^ 2 * uY l k A B r := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hl
  rw [deriv_deriv_uY n A B hk hr, deriv_uY n A B hk hr, d2Y, dY, uY]
  have hr' := hr.ne'
  simp only [Nat.add_sub_cancel]
  generalize jTilde (n + 1) (k * r) = a
  generalize jTilde (n + 1 + 1) (k * r) = b
  generalize r ^ n = P
  push_cast
  field_simp
  ring

/-- **(E.2), the equation of `u^Y_l`**, p. 75: with `p_l = C_l r^l`, `C_l = λ A_l` and
`λ = k²`,

`-Δ_r u^Y_l - (2 μ_l u^X_l - (μ_l + 2) u^Y_l) / r² + l C_l r^(l-1) = λ u^Y_l`,

where `Δ_r u = u'' + (2 / r) u'`. -/
theorem eq_E_2_Y (hl : 1 ≤ l) (hk : 0 < k) (hr : 0 < r) (A B : ℝ) :
    -(deriv (deriv (uY l k A B)) r + 2 / r * deriv (uY l k A B) r) -
        (2 * (l * (l + 1)) * uX l k A B r - (l * (l + 1) + 2) * uY l k A B r) / r ^ 2 +
        l * (k ^ 2 * A) * r ^ (l - 1) = k ^ 2 * uY l k A B r := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hl
  rw [deriv_deriv_uY n A B hk hr, deriv_uY n A B hk hr, uX_eq n A B hk hr, d2Y, dY, xX, uY]
  have hr' := hr.ne'
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
  simp only [Nat.add_sub_cancel]
  generalize jTilde (n + 1) (k * r) = a
  generalize jTilde (n + 1 + 1) (k * r) = b
  generalize r ^ n = P
  push_cast
  field_simp
  ring

/-- **(E.2), the equation of `u^X_l`**, p. 75: with `C_l = λ A_l` and `λ = k²`,

`-Δ_r u^X_l - (2 u^Y_l - μ_l u^X_l) / r² + C_l r^(l-1) = λ u^X_l`.

"It is not hard to check that the pair indeed solves (E.2)" (p. 76). -/
theorem eq_E_2_X (hl : 1 ≤ l) (hk : 0 < k) (hr : 0 < r) (A B : ℝ) :
    -(deriv (deriv (uX l k A B)) r + 2 / r * deriv (uX l k A B) r) -
        (2 * uY l k A B r - l * (l + 1) * uX l k A B r) / r ^ 2 + k ^ 2 * A * r ^ (l - 1) =
      k ^ 2 * uX l k A B r := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hl
  rw [deriv_deriv_uX n A B hk hr, deriv_uX n A B hk hr, uX_eq n A B hk hr, d2X, dX, xX, uY]
  have hr' := hr.ne'
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
  simp only [Nat.add_sub_cancel]
  generalize jTilde (n + 1) (k * r) = a
  generalize jTilde (n + 1 + 1) (k * r) = b
  generalize r ^ n = P
  push_cast
  field_simp
  ring

/-- **(E.2), the equation of `u^Z_l`**, p. 75, with the solution of Step 5 (p. 77):
`u^Z_l(r) = J_{l+1/2}(k r) / √r` solves `-Δ_r u + (μ_l / r²) u = λ u` with `λ = k²`. -/
theorem eq_E_2_Z (l : ℕ) (hk : 0 < k) (hr : 0 < r) :
    -(deriv (deriv (psiZProfile l k)) r + 2 / r * deriv (psiZProfile l k) r) +
        l * (l + 1) / r ^ 2 * psiZProfile l k r = k ^ 2 * psiZProfile l k r := by
  rw [deriv_deriv_psiZProfile l hk hr, deriv_psiZProfile l hk hr,
    psiZProfile_eq_mul_jTilde l hk hr, d2Z, dZ]
  have hr' := hr.ne'
  generalize jTilde l (k * r) = a
  generalize jTilde (l + 1) (k * r) = b
  generalize k ^ (3 / 2 : ℝ) = κ
  field_simp
  ring

/-- **(E.5)**, p. 76: the boundary condition of `u^Y_l` at `r = 1`, with `p_l(1) = C_l = k² A_l`:

`(u^Y_l)'(1) - p_l(1) = B_l k j̃_l'(k) - (k² - l (l - 1)) A_l`. -/
theorem uY_boundary_eq (hl : 1 ≤ l) (hk : 0 < k) (A B : ℝ) :
    deriv (uY l k A B) 1 - k ^ 2 * A =
      B * k * deriv (jTilde l) k - (k ^ 2 - l * (l - 1)) * A := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hl
  rw [deriv_uY n A B hk one_pos, deriv_jTilde (n + 1) hk, dY]
  have hk' := hk.ne'
  simp only [one_pow, div_one, mul_one]
  generalize jTilde (n + 1) k = a
  generalize jTilde (n + 1 + 1) k = b
  push_cast
  field_simp
  ring

/-- **The boundary condition of `u^X_l`**, p. 76:

`(u^X_l)'(1) = -(B_l / μ_l) ((k² - (l - 1)(l + 2)) j̃_l(k) + k j̃_l'(k)) + (l - 1) A_l`,

"where we use that `j̃_l(k r)` is a homogeneous solution to (E.4)". -/
theorem deriv_uX_one (hl : 1 ≤ l) (hk : 0 < k) (A B : ℝ) :
    deriv (uX l k A B) 1 =
      -(B / (l * (l + 1))) * ((k ^ 2 - (l - 1) * (l + 2)) * jTilde l k + k * deriv (jTilde l) k) +
        (l - 1) * A := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hl
  rw [deriv_uX n A B hk one_pos, deriv_jTilde (n + 1) hk, dX]
  have hk' := hk.ne'
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
  simp only [one_pow, div_one, mul_one]
  generalize jTilde (n + 1) k = a
  generalize jTilde (n + 1 + 1) k = b
  push_cast
  field_simp
  ring

/-- **"By (E.5), this becomes"**, p. 76: when the boundary condition (E.5) of `u^Y_l` holds,

`μ_l (u^X_l)'(1) = -B_l (k² - (l - 1)(l + 2)) j̃_l(k) - (k² - l (l - 1)(l + 2)) A_l`. -/
theorem mul_deriv_uX_one_of_eq_E_5 (hl : 1 ≤ l) (hk : 0 < k) (A B : ℝ)
    (h5 : deriv (uY l k A B) 1 - k ^ 2 * A = 0) :
    l * (l + 1) * deriv (uX l k A B) 1 =
      -B * (k ^ 2 - (l - 1) * (l + 2)) * jTilde l k - (k ^ 2 - l * (l - 1) * (l + 2)) * A := by
  rw [uY_boundary_eq hl hk] at h5
  rw [deriv_uX_one hl hk]
  have hl0 : (l : ℝ) ≠ 0 := by positivity
  have hl1 : ((l : ℝ) + 1) ≠ 0 := by positivity
  generalize jTilde l k = a at h5 ⊢
  generalize deriv (jTilde l) k = d at h5 ⊢
  field_simp
  linear_combination -h5

/-- **(E.6)**, p. 76, with the coefficients printed after it: for
`A_l = -(k² - (l - 1)(l + 2)) j̃_l(k)` and `B_l = k² - l (l - 1)(l + 2)` the boundary expression
(E.5) of `u^Y_l` is the left side of (6.4), and `μ_l (u^X_l)'(1)` is minus that. So both
boundary conditions hold exactly when `k` is a root of (6.4). -/
theorem meridional_boundary_eq (hl : 1 ≤ l) (hk : 0 < k) :
    deriv (uY l k (-(k ^ 2 - (l - 1) * (l + 2)) * jTilde l k)
          (k ^ 2 - l * (l - 1) * (l + 2))) 1 -
        k ^ 2 * (-(k ^ 2 - (l - 1) * (l + 2)) * jTilde l k) = lhs64 l k ∧
      l * (l + 1) * deriv (uX l k (-(k ^ 2 - (l - 1) * (l + 2)) * jTilde l k)
        (k ^ 2 - l * (l - 1) * (l + 2))) 1 = -lhs64 l k := by
  have hl0 : (l : ℝ) ≠ 0 := by positivity
  have hl1 : ((l : ℝ) + 1) ≠ 0 := by positivity
  rw [uY_boundary_eq hl hk, deriv_uX_one hl hk, lhs64]
  generalize jTilde l k = a
  generalize deriv (jTilde l) k = d
  constructor
  · ring
  · field_simp
    ring

/-- A homogeneous system of two equations in two unknowns has a nonzero solution exactly when
its determinant vanishes. -/
private theorem exists_ne_zero_iff_det {a b c d : ℝ} :
    (∃ A B : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧ a * A + b * B = 0 ∧ c * A + d * B = 0) ↔
      a * d - b * c = 0 := by
  constructor
  · rintro ⟨A, B, hne, h1, h2⟩
    rcases hne with hA | hB
    · have h : (a * d - b * c) * A = 0 := by linear_combination d * h1 - b * h2
      exact (mul_eq_zero.mp h).resolve_right hA
    · have h : (a * d - b * c) * B = 0 := by linear_combination a * h2 - c * h1
      exact (mul_eq_zero.mp h).resolve_right hB
  · intro h
    by_cases hab : a = 0 ∧ b = 0
    · by_cases hcd : c = 0 ∧ d = 0
      · exact ⟨1, 0, Or.inl one_ne_zero, by rw [hab.1]; ring, by rw [hcd.1]; ring⟩
      · refine ⟨d, -c, ?_, by rw [hab.1, hab.2]; ring, by ring⟩
        by_contra hne
        push Not at hne
        exact hcd ⟨neg_eq_zero.mp hne.2, hne.1⟩
    · refine ⟨b, -a, ?_, by ring, by linear_combination -h⟩
      by_contra hne
      push Not at hne
      exact hab ⟨neg_eq_zero.mp hne.2, hne.1⟩

/-- **"To ensure nontrivial solutions with `A_l` and `B_l`, we require that (6.4) holds"**,
p. 76. For `l ≥ 1` and `k > 0`, there are coefficients `A_l`, `B_l`, not both zero, for which
`(u^Y_l, u^X_l)` satisfies the two boundary conditions `(u^Y_l)'(1) - p_l(1) = 0` and
`(u^X_l)'(1) = 0`, if and only if `k` is a root of (6.4). -/
theorem exists_boundary_iff_lhs64 (hl : 1 ≤ l) (hk : 0 < k) :
    (∃ A B : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧ deriv (uY l k A B) 1 - k ^ 2 * A = 0 ∧
        deriv (uX l k A B) 1 = 0) ↔ lhs64 l k = 0 := by
  have hl0 : (l : ℝ) ≠ 0 := by positivity
  have hl1 : ((l : ℝ) + 1) ≠ 0 := by positivity
  have hsys (A B : ℝ) : (deriv (uY l k A B) 1 - k ^ 2 * A = 0 ∧ deriv (uX l k A B) 1 = 0) ↔
      (-(k ^ 2 - l * (l - 1)) * A + k * deriv (jTilde l) k * B = 0 ∧
        ((l : ℝ) - 1) * A + -(((k ^ 2 - (l - 1) * (l + 2)) * jTilde l k +
          k * deriv (jTilde l) k) / (l * (l + 1))) * B = 0) := by
    rw [uY_boundary_eq hl hk, deriv_uX_one hl hk]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linear_combination h1, by linear_combination h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linear_combination h1, by linear_combination h2⟩
  simp only [hsys]
  rw [exists_ne_zero_iff_det, lhs64]
  generalize jTilde l k = a
  generalize deriv (jTilde l) k = d
  constructor
  · intro h
    field_simp at h
    linear_combination h
  · intro h
    field_simp
    linear_combination h

/-- **(E.7)**, p. 77: the boundary condition of `u^Z_l(r) = J_{l+1/2}(k r) / √r` at `r = 1`:
`(u^Z_l)'(1) = k J'_{l+1/2}(k) - (1/2) J_{l+1/2}(k)`, the left side of (6.3). -/
theorem azimuthal_boundary_eq (l : ℕ) (hk : 0 < k) : deriv (psiZProfile l k) 1 = lhs63 l k := by
  rw [deriv_psiZProfile l hk one_pos, dZ, lhs63, (hasDerivAt_besselJ ((l : ℝ) + 1 / 2) hk).deriv,
    jTilde_succ, jTilde, show (l : ℝ) + 1 / 2 + 1 = l + 3 / 2 by ring]
  have hκ := (Real.rpow_pos_of_pos hk (3 / 2)).ne'
  have hk' := hk.ne'
  simp only [one_pow, div_one, mul_one]
  generalize besselJ (l + 1 / 2) k = J
  generalize besselJ (l + 3 / 2) k = Jp
  generalize k ^ (3 / 2 : ℝ) = κ at hκ ⊢
  field_simp
  ring

/-- **Step 3, the degree `l = 0`** (v3, p. 76): "When `l = 0`, the divergence-free condition
(E.3) forces `u^Y_l = 0`." For `l = 0` the condition is `u' + (2 / r) u = 0`, so `r² u` is
constant on `(0, ∞)`, and a solution that is bounded near `0` vanishes. -/
theorem eq_zero_of_eq_E_3_degree_zero {u u' : ℝ → ℝ}
    (hu : ∀ r, 0 < r → HasDerivAt u (u' r) r) (hE3 : ∀ r, 0 < r → u' r + 2 / r * u r = 0)
    (hbdd : ∃ C δ : ℝ, 0 < δ ∧ ∀ r, 0 < r → r < δ → |u r| ≤ C) {r : ℝ} (hr : 0 < r) :
    u r = 0 := by
  obtain ⟨C, δ, hδ, hC⟩ := hbdd
  -- `r² u` has derivative zero on `(0, ∞)`
  have hg (s : ℝ) (hs : s ∈ Set.Ioi (0 : ℝ)) :
      HasDerivWithinAt (fun t ↦ t ^ 2 * u t) 0 (Set.Ioi 0) s := by
    have hs0 : (0 : ℝ) < s := hs
    have h := ((hasDerivAt_pow 2 s).mul (hu s hs0)).hasDerivWithinAt (s := Set.Ioi 0)
    refine h.congr_deriv ?_
    have he := hE3 s hs0
    have hs' := hs0.ne'
    field_simp at he
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    linear_combination s * he
  have hconst (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : b ^ 2 * u b = a ^ 2 * u a := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hg
      (fun _ _ ↦ by simp) (convex_Ioi 0) (Set.mem_Ioi.mpr ha) (Set.mem_Ioi.mpr hb)
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
    exact h
  -- the constant is zero, because `u` is bounded near `0`
  have hzero : r ^ 2 * u r = 0 := by
    refine abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _))
    rw [zero_add]
    set K := |C| + 1 with hK
    have hKpos : 0 < K := by positivity
    set s := min (δ / 2) (√(ε / K)) with hs
    have hspos : 0 < s := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
    have hsδ : s < δ := (min_le_left _ _).trans_lt (by linarith)
    have hs2 : s ^ 2 ≤ ε / K := by
      have h1 : s ≤ √(ε / K) := min_le_right _ _
      calc s ^ 2 ≤ √(ε / K) ^ 2 := pow_le_pow_left₀ hspos.le h1 2
        _ = ε / K := Real.sq_sqrt (by positivity)
    rw [hconst s r hspos hr, abs_mul, abs_of_nonneg (sq_nonneg s)]
    calc s ^ 2 * |u s| ≤ ε / K * K := by
          refine mul_le_mul hs2 ((hC s hspos hsδ).trans ?_) (abs_nonneg _) (by positivity)
          rw [hK]
          linarith [le_abs_self C]
      _ = ε := by field_simp
  exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero 2 hr.ne')

/-! ### (E.1): the strong form for the modes -/

/-- **(E.1)**, p. 75, for the modes of Lemma 4: at a root `α` of the printed equation of its
family, LeanPDE's field `mode R k l α` with the pressure `modePressure R k l α` solves

`-Δψ + ∇p = (α / R)² ψ`,  `div ψ = 0`  on `ℝ³`, and  `∂ₙψ - p n = 0`  on the sphere `|x| = R`,

with the normal `n = x / R`. The eigenfunctions of Lemma 4 are constant multiples of these
fields (`besselBasis_eq_besselBasisScale_smul`). The paper derives (E.1) from the variational
problem; here the modes are shown to solve (E.1), which gives their weak equation
(`isWeakEigen_meridional`, `isWeakEigen_azimuthal`), and completeness gives that there are no other
eigenfunctions (`exists_isRoot_of_eigen`). -/
theorem mode_strong_eigen {R : ℝ} (hR : 0 < R) {k : ModeKind} {l : ℕ} {α : ℝ} (h : IsRoot k l α) :
    (∀ (x : ℝ^3) (i : Fin 3), -laplacian (fun y ↦ mode R k l α y i) x +
        ∂[i] (modePressure R k l α) x = (α / R) ^ 2 * mode R k l α x i) ∧
      (∀ x : ℝ^3, divergence (mode R k l α) x = 0) ∧
      ∀ x : ℝ^3, ‖x‖ = R → ∀ i : Fin 3,
        ∑ j, ∂[j] (fun y ↦ mode R k l α y i) x * x j - modePressure R k l α x * x i = 0 := by
  refine ⟨fun x i ↦ ?_, mode_divergence_eq_zero R k l α, fun x hx i ↦ ?_⟩
  · linear_combination -mode_stokes_eigen R k l α x i
  · rw [mode_boundary hR.ne' (isRoot_iff.mp h).2 hx i, sub_self]

end NavierStokes.Nonuniqueness.Exact.Ball
