/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Ball.RootInterlacing
public import Upstream.PDEAtlas.Fluid.Stokes.Ball.Basis
public import PDE.Fluid.Stokes.Ball.EigenExpansion

/-!
# Lemma 4: the eigenpairs of the ball in Bessel functions

## Motivation

The spectral basis of Section 6.2 of Hou, Wang and Yang consists of the eigenfunctions of
`‖∇u‖² / ‖u‖²` on divergence-free axisymmetric fields of a ball, with no boundary condition.
Lemma 4 (arXiv:2509.25116v3, p. 62) writes them down: the constant field `e_z` with eigenvalue
`0`, and two families `ψ^Z_{ml}` and `ψ^Y_{ml}` in `J_{l+1/2}` whose eigenvalues are the squares
of the positive roots of (6.3) and (6.4). Are these formulas eigenfunctions, and are there no
other eigenvalues?

## The idea

LeanPDE has the modes as smooth fields on `ℝ³` in Cartesian form, and `besselBasis R k l α` is
the mode in the paper's normalization. In the spherical frame its components are those of the
printed `ψ^Y_{ml}` and `ψ^Z_{ml}`: with `J_{l+1/2}(x) = √(2x/π) j_l(x)` the printed
`A_{ml}`, `B_{ml}`, `j̃_l` and `j̃_l'` turn into the coefficients and the spherical Bessel
functions of LeanPDE, and the three-term recurrence matches the two forms of the `X_l` component.
Each mode solves `-Δψ + ∇p = (α/R)² ψ` in the ball with `∂ₙψ = p n` on the sphere when `α` is a
root, and Green's identity turns this into the weak eigenvalue equation against every
divergence-free field. Conversely a weak eigenfunction is expanded in vector spherical harmonics,
and each degree gives a multiple of a mode with the same eigenvalue, so a nonzero eigenvalue is
the square of a root.

## Main results

All of them hold for every radius `R > 0`, every degree `l ≥ 1` and every root (scope: all).

* `coeffA`, `coeffB`, `psiYRadial`, `psiYPolar`, `psiZProfile`: the printed coefficients and
  radial profiles.
* `IsRoot`, `isRoot_iff`, `exists_isRoot`: the positive roots of (6.3) and (6.4), their link to
  LeanPDE's boundary functions, and that they exist.
* `IsWeakEigen`: the weak form of the eigenvalue problem (6.2).
* `isWeakEigen_zeroMode`: `λ = 0` with `ψ = (cos θ, -sin θ, 0)`.
* `isWeakEigen_azimuthal`, `isWeakEigen_meridional`: the two families are smooth, divergence free,
  satisfy the eigenvalue problem with eigenvalue `(α / R)²`, and have the printed components. They
  are not zero for `l ≥ 1`, in the case of `Y` when `α² ≠ l(l-1)(l+2)`
  (`PDE.Fluid.Stokes.Ball.integral_norm_sq_besselBasis_pos`, staged).
* `exists_isRoot_of_eigen`: every nonzero eigenvalue of a weak eigenfunction in a symmetry sector is
  `(α / R)²` for a root `α`.
* `besselBasis_scaling_parity`: scaling to the radius `R` and the parity of the two families.

## Relations

The fields are `PDE.Fluid.Stokes.Ball.besselBasis` and `zeroMode`. The components come from
`besselBasis_meridional_point` and `besselBasis_azimuthal_point`, the eigenvalue equation from
`besselBasis_weak_eigen` (staged in `Upstream/PDEAtlas/Fluid/Stokes/Ball/Basis.lean`), and the
converse from `eigen_mem_closure_modes`. The roots are those of the module `BoundaryEquations`,
and `exists_isRoot` uses `existsUnique_root63` and `existsUnique_root64` of the module
`RootInterlacing`. The module `SpectralBasis` of this folder takes the radius `32` and the roots
below `100`.

## What stays open

* At a root of (6.4) with `α² = l(l-1)(l+2)` the printed `A_{ml}` and `B_{ml}` both vanish, so
  the printed `ψ^Y_{ml}` is zero there, while LeanPDE's `mode` is a nonzero eigenfunction. No
  such root lies below `100` (`sq_ne_of_isRoot_of_lt` in the module `RootTable`); for all `l` it
  is not proved here (it would follow from the Hermite-Lindemann theorem). At such a root the
  field of `isWeakEigen_meridional` is the zero field.
* The eigenvalue problem is taken in each symmetry sector separately, as Remark 11 does. The
  max-min formula (6.2) itself is `exists_maxmin_eigenpairs` in the module `MaxMin` of this folder.
* `exists_isRoot_of_eigen` gives the eigenvalue. That the eigenfunction is a combination of the
  modes of that eigenvalue is LeanPDE's `eigen_mem_closure_modes`, used as it stands.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3): Section 5.6, (5.10), p. 53;
  (6.2), p. 61; Lemma 4 and Remark 11, p. 62; Appendix E, pp. 74-77.
-/

@[expose] public noncomputable section

open MeasureTheory Real PDE.Analysis.SpecialFunctions PDE.Fluid.Stokes.Ball
open PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open PDE (partialDeriv divergence)
open scoped RealInnerProductSpace ContDiff

namespace NavierStokes.Nonuniqueness.Exact.Ball

/-! ### The printed coefficients and profiles -/

/-- `A_{ml} = -(α² - (l-1)(l+2)) j̃_l(α)` of Lemma 4 (v3, p. 62), for the root `α = α^Y_{ml}`. -/
def coeffA (l : ℕ) (α : ℝ) : ℝ :=
  -(α ^ 2 - (l - 1) * (l + 2)) * jTilde l α

/-- `B_{ml} = (α² - l(l-1)(l+2)) / α^(3/2)` of Lemma 4 (v3, p. 62), for the root
`α = α^Y_{ml}`. -/
def coeffB (l : ℕ) (α : ℝ) : ℝ :=
  (α ^ 2 - l * (l - 1) * (l + 2)) / α ^ (3 / 2 : ℝ)

/-- The component of `ψ^Y_{ml}` along `Y_l = S_l e_r` (Lemma 4, v3 p. 62):
`α^(3/2) B_{ml} j̃_l(α r) + l A_{ml} r^(l-1)`. -/
def psiYRadial (l : ℕ) (α r : ℝ) : ℝ :=
  α ^ (3 / 2 : ℝ) * coeffB l α * jTilde l (α * r) + l * coeffA l α * r ^ (l - 1)

/-- The component of `ψ^Y_{ml}` along `X_l = S_l' e_θ` (Lemma 4, v3 p. 62):
`(α^(3/2) B_{ml} / μ_l) (r α j̃_l'(α r) + 2 j̃_l(α r)) + A_{ml} r^(l-1)` with `μ_l = l (l + 1)`. -/
def psiYPolar (l : ℕ) (α r : ℝ) : ℝ :=
  α ^ (3 / 2 : ℝ) * coeffB l α / (l * (l + 1)) *
      (r * α * deriv (jTilde l) (α * r) + 2 * jTilde l (α * r)) +
    coeffA l α * r ^ (l - 1)

/-- The component of `ψ^Z_{ml}` along `Z_l = S_l' e_φ` (Lemma 4, v3 p. 62):
`J_{l+1/2}(α r) / √r`. -/
def psiZProfile (l : ℕ) (α r : ℝ) : ℝ :=
  besselJ (l + 1 / 2) (α * r) / √r

/-- `A_{ml}` is LeanPDE's `besselBasisCoefficientA`. -/
theorem coeffA_eq (l : ℕ) {α : ℝ} (hα : 0 < α) : coeffA l α = besselBasisCoefficientA l α := by
  rw [coeffA, jTilde_eq l hα, besselBasisCoefficientA]
  ring

/-- `α^(3/2) B_{ml} = α² - l(l-1)(l+2)`, the intermediate coefficient `B_l` of Appendix E. -/
theorem rpow_mul_coeffB (l : ℕ) {α : ℝ} (hα : 0 < α) :
    α ^ (3 / 2 : ℝ) * coeffB l α = α ^ 2 - l * (l - 1) * (l + 2) := by
  rw [coeffB, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hα _).ne']

/-- The printed `Y_l` component in spherical Bessel functions, in the form of
`besselBasis_meridional_point`. -/
theorem psiYRadial_eq (l : ℕ) {α s : ℝ} (hα : 0 < α) (hs : 0 < s) :
    psiYRadial l α s = l * besselBasisCoefficientA l α * s ^ (l - 1) +
      besselBasisCoefficientB l α * sphericalBesselJ l (α * s) / s := by
  rw [psiYRadial, rpow_mul_coeffB l hα, coeffA_eq l hα, jTilde_eq l (mul_pos hα hs),
    besselBasisCoefficientB]
  field_simp
  ring

/-- The printed `X_l` component in spherical Bessel functions, in the form of
`besselBasis_meridional_point`. -/
theorem psiYPolar_eq {l : ℕ} (hl : 1 ≤ l) {α s : ℝ} (hα : 0 < α) (hs : 0 < s) :
    psiYPolar l α s = besselBasisCoefficientA l α * s ^ (l - 1) +
      besselBasisCoefficientB l α / (l * (l + 1)) *
        (α * sphericalBesselJ (l - 1) (α * s) - l * sphericalBesselJ l (α * s) / s) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
  have hx := mul_pos hα hs
  have hsx := (Real.sqrt_pos.mpr hx).ne'
  have hrec := mul_sphericalBesselJ_add_sphericalBesselJ m (α * s)
  rw [psiYPolar, rpow_mul_coeffB _ hα, coeffA_eq _ hα, (hasDerivAt_jTilde _ hx).deriv,
    jTilde_eq _ hx, besselJ_add_half _ hx.le, besselJ_add_three_halves _ hx.le,
    PDE.Analysis.rpow_three_halves_eq_mul_sqrt hx.le,
    besselBasisCoefficientB, Nat.add_sub_cancel,
    show 2 * (α * s) / π = 2 / π * (α * s) by ring, Real.sqrt_mul (by positivity)]
  generalize sphericalBesselJ m (α * s) = j₀ at hrec ⊢
  generalize sphericalBesselJ (m + 1) (α * s) = j₁ at hrec ⊢
  generalize sphericalBesselJ (m + 1 + 1) (α * s) = j₂ at hrec ⊢
  generalize besselBasisCoefficientA (m + 1) α = A
  push_cast at hrec ⊢
  field_simp
  linear_combination (-(α ^ 2 - (m + 1) * m * (m + 3)) * √(2 / π)) * hrec

/-- The printed `Z_l` profile in spherical Bessel functions: `√(2α/π) j_l(α s)`. -/
theorem psiZProfile_eq (l : ℕ) {α s : ℝ} (hα : 0 < α) (hs : 0 < s) :
    psiZProfile l α s = √(2 * α / π) * sphericalBesselJ l (α * s) := by
  have hss := (Real.sqrt_pos.mpr hs).ne'
  rw [psiZProfile, besselJ_add_half l (mul_pos hα hs).le,
    show 2 * (α * s) / π = 2 * α / π * s by ring, Real.sqrt_mul (by positivity)]
  field_simp

/-! ### The eigenfunctions in the spherical frame -/

/-- **Lemma 4, Case 2, the eigenfunction `ψ^Y_{ml}`** (v3, p. 62; Remark 11 for the radius). Let
`l ≥ 1` and let `α > 0` be a root of (6.4). At the point of radius `r > 0`, polar angle `θ` and
azimuth `φ`, the basis function `besselBasis R meridional l α` of the ball of radius `R` is
`(α^(3/2) B j̃_l(α s) + l A s^(l-1)) Y_l(θ) +
((α^(3/2) B / μ_l) (s α j̃_l'(α s) + 2 j̃_l(α s)) + A s^(l-1)) X_l(θ)` at `s = r / R`, with
`Y_l = S_l e_r`, `X_l = S_l' e_θ` and the printed `A = A_{ml}`, `B = B_{ml}`. -/
theorem besselBasis_meridional_point_eq {R α : ℝ} (hR : 0 < R) (hα : 0 < α) {l : ℕ}
    (hl : 1 ≤ l) (hroot : lhs64 l α = 0) {r : ℝ} (hr : 0 < r) (θ φ : ℝ) :
    besselBasis R .meridional l α (point r θ φ) =
      (psiYRadial l α (r / R) * zonalHarmonic l θ) • radialFrame θ φ +
        (psiYPolar l α (r / R) * zonalHarmonicDeriv l θ) • polarFrame θ φ := by
  rw [besselBasis_meridional_point hR.ne' hα.ne' hl ((lhs64_eq_zero_iff l hα).mp hroot) hr.ne',
    psiYRadial_eq l hα (div_pos hr hR), psiYPolar_eq hl hα (div_pos hr hR)]

/-- **Lemma 4, Case 1, the eigenfunction `ψ^Z_{ml}`** (v3, p. 62; Remark 11 for the radius). For
`α > 0`, at the point of radius `r > 0`, polar angle `θ` and azimuth `φ`, the basis function
`besselBasis R azimuthal l α` of the ball of radius `R` is `(J_{l+1/2}(α s) / √s) Z_l(θ)` at
`s = r / R`, with `Z_l = S_l' e_φ`. -/
theorem besselBasis_azimuthal_point_eq {R α : ℝ} (hR : 0 < R) (hα : 0 < α) (l : ℕ) {r : ℝ}
    (hr : 0 < r) (θ φ : ℝ) :
    besselBasis R .azimuthal l α (point r θ φ) =
      (psiZProfile l α (r / R) * zonalHarmonicDeriv l θ) • azimuthalFrame φ := by
  rw [besselBasis_azimuthal_point hR.ne', psiZProfile_eq l hα (div_pos hr hR)]

/-! ### The roots and the eigenvalue equation -/

/-- A positive root of the printed equation of a family: (6.4) for the `Y` modes (`meridional`)
and (6.3) for the `Z` modes (`azimuthal`). These are the `α^Y_{l,m}` and `α^Z_{l,m}` of Lemma 4
(v3, p. 62). -/
def IsRoot (k : ModeKind) (l : ℕ) (α : ℝ) : Prop :=
  0 < α ∧ match k with
    | .meridional => lhs64 l α = 0
    | .azimuthal => lhs63 l α = 0

/-- The positive roots of the printed equations are the positive zeros of LeanPDE's boundary
functions. -/
theorem isRoot_iff {k : ModeKind} {l : ℕ} {α : ℝ} :
    IsRoot k l α ↔ 0 < α ∧ boundaryFunction k l α = 0 := by
  cases k
  · exact and_congr_right fun h ↦ lhs64_eq_zero_iff l h
  · exact and_congr_right fun h ↦ lhs63_eq_zero_iff l h

/-- **Roots exist**: for every `l ≥ 1` each of (6.3) and (6.4) has a positive root, the one
between the first two breakpoints of Lemma 5. -/
theorem exists_isRoot (k : ModeKind) {l : ℕ} (hl : 1 ≤ l) : ∃ α, IsRoot k l α := by
  cases k
  · obtain ⟨β, hβ, hβr⟩ := exists_strictMono_range_eq_breakpoints l
    obtain ⟨α, ⟨hα, h⟩, -⟩ := existsUnique_root64 hl (hβ zero_lt_one)
      (hβr ▸ Set.mem_range_self 0) (hβr ▸ Set.mem_range_self 1)
      fun _ hx ↦ hβr ▸ notMem_range_of_mem_Ioo_succ hβ 0 hx
    exact ⟨α, (nonneg_of_mem_breakpoints (hβr ▸ Set.mem_range_self 0)).trans_lt hα.1, h⟩
  · obtain ⟨β, hβ, hβr⟩ := exists_strictMono_range_eq_besselZeros l
    obtain ⟨α, ⟨hα, h⟩, -⟩ := existsUnique_root63 hl (hβ zero_lt_one)
      (hβr ▸ Set.mem_range_self 0) (hβr ▸ Set.mem_range_self 1)
      fun _ hx ↦ hβr ▸ notMem_range_of_mem_Ioo_succ hβ 0 hx
    exact ⟨α, ((hβr ▸ Set.mem_range_self 0 : β 0 ∈ besselZeros l).1).trans_lt hα.1, h⟩

/-- The weak form of the eigenvalue problem (6.2) on the ball `B(0, R)`, in the form of the
variation of Appendix E, Step 1 (v3, p. 75): `∫ ∇ψ : ∇v = μ ∫ ψ · v` for every weakly
divergence-free field `v` with integrable components and integrable weak derivatives `Dv`. No
boundary condition is imposed on `v`, so the natural condition `∂ₙψ = p n` is part of it. -/
def IsWeakEigen (R μ : ℝ) (ψ : ℝ^3 → ℝ^3) : Prop :=
  ∀ (v : ℝ^3 → ℝ^3) (Dv : Fin 3 → Fin 3 → ℝ^3 → ℝ),
    (∀ i, IntegrableOn (fun x ↦ v x i) (Metric.ball (0 : ℝ^3) R)) →
    (∀ i j, IntegrableOn (Dv i j) (Metric.ball (0 : ℝ^3) R)) →
    (∀ i j, SobolevSpace.HasWeakDerivativeOn (Metric.ball (0 : ℝ^3) R) [j]
      (fun x ↦ v x i) (Dv i j)) →
    (∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^3) R)), ∑ i, Dv i i x = 0) →
    ∫ x in Metric.ball (0 : ℝ^3) R, ∑ i, ∑ j, ∂[j] (fun y ↦ ψ y i) x * Dv i j x =
      μ * ∫ x in Metric.ball (0 : ℝ^3) R, ⟪ψ x, v x⟫

/-! ### Lemma 4, clause by clause -/

/-- **Lemma 4, the first eigenpair** (v3, p. 62): `λ^s_0 = 0` and `ψ^s_0 = (cos θ, -sin θ, 0)`.
The constant field `e_z` satisfies the eigenvalue problem with eigenvalue `0` on every ball, and
in the spherical frame it is `cos θ e_r - sin θ e_θ`. -/
theorem isWeakEigen_zeroMode (R : ℝ) :
    IsWeakEigen R 0 zeroMode ∧ ∀ r θ φ,
      zeroMode (point r θ φ) = Real.cos θ • radialFrame θ φ - Real.sin θ • polarFrame θ φ :=
  ⟨fun v Dv _ _ _ _ ↦ zeroMode_weak_eigen R Dv v, zeroMode_point⟩

/-- **Lemma 4, Case 1: `i = Z`** (v3, p. 62; Remark 11 for the radius `R`). Let `α > 0` be a root
of (6.3). The field `ψ^Z = besselBasis R azimuthal l α` is smooth and divergence free, satisfies
the eigenvalue problem on `B(0, R)` with eigenvalue `(α / R)²`, and at radius `r > 0` it is
`(J_{l+1/2}(α r / R) / √(r / R)) Z_l(θ)`. The eigenvalue equation is LeanPDE's `mode_weak_eigen`,
proved from the equation `-Δψ = (α/R)² ψ` and the boundary condition by Green's identity. -/
theorem isWeakEigen_azimuthal {R : ℝ} (hR : 0 < R) {l : ℕ} {α : ℝ} (h : IsRoot .azimuthal l α) :
    ContDiff ℝ ∞ (besselBasis R .azimuthal l α) ∧
      (∀ x, divergence (besselBasis R .azimuthal l α) x = 0) ∧
      IsWeakEigen R ((α / R) ^ 2) (besselBasis R .azimuthal l α) ∧
      ∀ r, 0 < r → ∀ θ φ, besselBasis R .azimuthal l α (point r θ φ) =
        (psiZProfile l α (r / R) * zonalHarmonicDeriv l θ) • azimuthalFrame φ :=
  ⟨besselBasis_contDiff R _ l α, besselBasis_divergence_eq_zero R _ l α,
    fun _ _ hv hDv hweak hdiv ↦ besselBasis_weak_eigen hR (isRoot_iff.mp h).2 hv hDv hweak hdiv,
    fun _ hr θ φ ↦ besselBasis_azimuthal_point_eq hR h.1 l hr θ φ⟩

/-- **Lemma 4, Case 2: `i = Y`** (v3, p. 62; Remark 11 for the radius `R`). Let `l ≥ 1` and let
`α > 0` be a root of (6.4). The field `ψ^Y = besselBasis R meridional l α` is smooth and
divergence free, satisfies the eigenvalue problem on `B(0, R)` with eigenvalue `(α / R)²`, and at
radius `r > 0` it has the printed components along `Y_l` and `X_l`, with the printed `A_{ml}`
and `B_{ml}`, in the variable `r / R`. The eigenvalue equation is LeanPDE's `mode_weak_eigen`,
proved from `-Δψ + ∇p = (α/R)² ψ` and the boundary condition `∂ₙψ = p n` by Green's
identity. -/
theorem isWeakEigen_meridional {R : ℝ} (hR : 0 < R) {l : ℕ} (hl : 1 ≤ l) {α : ℝ}
    (h : IsRoot .meridional l α) :
    ContDiff ℝ ∞ (besselBasis R .meridional l α) ∧
      (∀ x, divergence (besselBasis R .meridional l α) x = 0) ∧
      IsWeakEigen R ((α / R) ^ 2) (besselBasis R .meridional l α) ∧
      ∀ r, 0 < r → ∀ θ φ, besselBasis R .meridional l α (point r θ φ) =
        (psiYRadial l α (r / R) * zonalHarmonic l θ) • radialFrame θ φ +
          (psiYPolar l α (r / R) * zonalHarmonicDeriv l θ) • polarFrame θ φ :=
  ⟨besselBasis_contDiff R _ l α, besselBasis_divergence_eq_zero R _ l α,
    fun _ _ hv hDv hweak hdiv ↦ besselBasis_weak_eigen hR (isRoot_iff.mp h).2 hv hDv hweak hdiv,
    fun _ hr θ φ ↦ besselBasis_meridional_point_eq hR h.1 hl h.2 hr θ φ⟩

/-- A nonzero element of the closed span of the modes of eigenvalue `μ ≠ 0` of a sector forces a
mode: `μ = (α / R)²` for a positive root `α` of (6.3) or (6.4) of some degree `l ≥ 1`, with the
parity of the sector. -/
theorem exists_isRoot_of_mem_closure_span_ballModes {R μ : ℝ} (hμ : μ ≠ 0) {odd : Bool}
    {f : Lp (ℝ^3) 2 (volume.restrict (Metric.ball (0 : ℝ^3) R))}
    (hf : f ∈ (Submodule.span ℝ (ballModes R μ odd)).topologicalClosure) (hne : f ≠ 0) :
    ∃ k l α, 1 ≤ l ∧ IsRoot k l α ∧ modeParity k l = sectorSign odd ∧ μ = (α / R) ^ 2 := by
  obtain ⟨g, hg⟩ : (ballModes R μ odd).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, Submodule.span_empty,
      ← SetLike.mem_coe, Submodule.topologicalClosure_coe, Submodule.bot_coe,
      closure_singleton] at hf
    exact hne hf
  rcases hg with ⟨k, l, α, hroot, hμα, hl, hpar, -⟩ | hg
  · have hα : α ≠ 0 := by
      rintro rfl
      exact hμ (by rw [← hμα, zero_div, zero_pow two_ne_zero])
    refine ⟨k, l, |α|, hl, isRoot_iff.mpr ⟨abs_pos.mpr hα, ?_⟩, hpar, ?_⟩
    · rcases abs_choice α with h | h
      · rwa [h]
      · rwa [h, boundaryFunction_neg]
    · rw [← hμα, div_pow, div_pow, sq_abs]
  · simp [hμ] at hg

/-- **Lemma 4, "the positive eigenvalues can be written as `(α^i_{l,m})²`"** (v3, p. 62). Let
`u ≠ 0` be a weak eigenfunction of eigenvalue `μ ≠ 0` on `B(0, R)` in one of the two symmetry
sectors: square integrable with square-integrable weak derivatives, weakly divergence free,
invariant under the rotations about the axis, of parity `sectorSign odd` under the equatorial
reflection, with `∫ ∇u : ∇v = μ ∫ u · v` for every smooth divergence-free field `v` of the
sector. Then `μ = (α / R)²` for a positive root `α` of (6.3) or of (6.4) of some degree `l ≥ 1`,
whose mode has the parity of the sector. This is LeanPDE's `eigen_mem_closure_modes`: `u` lies in
the closed span of the modes of eigenvalue `μ`, so there is such a mode. -/
theorem exists_isRoot_of_eigen {R μ : ℝ} (hR : 0 < R) (hμ : μ ≠ 0) (odd : Bool) {u : ℝ^3 → ℝ^3}
    {Du : Fin 3 → Fin 3 → ℝ^3 → ℝ}
    (hu : MemLp u 2 (volume.restrict (Metric.ball (0 : ℝ^3) R)))
    (hDu : ∀ i j, MemLp (Du i j) 2 (volume.restrict (Metric.ball (0 : ℝ^3) R)))
    (hweak : ∀ i j, SobolevSpace.HasWeakDerivativeOn (Metric.ball (0 : ℝ^3) R) [j]
      (fun x ↦ u x i) (Du i j))
    (hdiv : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^3) R)), ∑ i, Du i i x = 0)
    (hrot : ∀ θ, ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^3) R)),
      u (axisRotation θ x) = axisRotation θ (u x))
    (hrefl : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^3) R)),
      u (equatorialReflection x) = sectorSign odd • equatorialReflection (u x))
    (heig : ∀ v : ℝ^3 → ℝ^3, ContDiff ℝ ∞ v → (∀ x, divergence v x = 0) →
      IsEquivariantUnderAxisRotation v →
      (∀ x, v (equatorialReflection x) = sectorSign odd • equatorialReflection (v x)) →
      ∫ x in Metric.ball (0 : ℝ^3) R, ∑ i, ∑ j, Du i j x * ∂[j] (fun y ↦ v y i) x =
        μ * ∫ x in Metric.ball (0 : ℝ^3) R, ⟪u x, v x⟫)
    (hne : hu.toLp u ≠ 0) :
    ∃ k l α, 1 ≤ l ∧ IsRoot k l α ∧ modeParity k l = sectorSign odd ∧ μ = (α / R) ^ 2 :=
  exists_isRoot_of_mem_closure_span_ballModes hμ
    (eigen_mem_closure_modes hR odd hu hDu hweak hdiv hrot hrefl heig) hne

/-- **Remark 11, scaling and parity** (v3, p. 62). On the ball of radius `R > 0` the basis
functions are those of the unit ball in the variable `x / R`, with eigenvalues `(α / R)²` in
place of `α²` (clauses 1 and 2), and under the equatorial reflection `σ` they have the parity
`(-1)^l` in the family `Y` and `(-1)^(l+1)` in the family `Z` (clause 3). So the even sector of
`U` keeps the `Y` modes of even degree and the `Z` modes of odd degree, and the odd sector of `v`
keeps the others. -/
theorem besselBasis_scaling_parity {R : ℝ} (hR : 0 < R) {k : ModeKind} {l : ℕ} {α : ℝ}
    (h : IsRoot k l α) :
    (∀ y, besselBasis R k l α (R • y) = besselBasis 1 k l α y) ∧
      IsWeakEigen R ((α / R) ^ 2) (besselBasis R k l α) ∧
      ∀ x, besselBasis R k l α (equatorialReflection x) =
        modeParity k l • equatorialReflection (besselBasis R k l α x) :=
  ⟨besselBasis_smul hR.ne' k l α,
    fun _ _ hv hDv hweak hdiv ↦ besselBasis_weak_eigen hR (isRoot_iff.mp h).2 hv hDv hweak hdiv,
    besselBasis_equatorialReflection R k l (Or.inr h.1.ne')⟩

end NavierStokes.Nonuniqueness.Exact.Ball
