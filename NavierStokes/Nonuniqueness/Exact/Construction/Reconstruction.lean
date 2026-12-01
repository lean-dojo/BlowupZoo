/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Construction.Harmonics
public import NavierStokes.Nonuniqueness.Exact.Construction.WeakForms
public import NavierStokes.Nonuniqueness.Profile.Eigenpair.RadialReconstruction
public import NavierStokes.Nonuniqueness.Profile.LinearizedResidual
public import NavierStokes.Nonuniqueness.Profile.CandidateSymmetry
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.Symmetry
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.ModeIndependence
public import PDE.Fluid.NavierStokes.Stationary.Linearization
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Sections 5.6 and 5.7: the divergence-free basis, (5.17) to (5.22)

## Motivation

Section 5.6 of arXiv:2509.25116v3 (pp. 55-56) expands the radial factors of the profile and of
the eigenfunction in trigonometric modes of the compactified radius and solves the
divergence-free condition (5.16) for the polar coefficients, (5.18) and (5.19). The paper states
that this defines a linear reconstruction map whose image is "precisely the truncated exactly
divergence-free subspace". Is that so, and what do (5.17) to (5.22) state exactly?

## The idea

All three radial bases of the paper are `sin ((2m + a) β + δ)`, `m ≥ 1`: the profile has
`(a, δ) = (-1, 0)`, the first column of the eigenfunction has `(-1, π/2)` (cosines), its other
columns have `(0, 0)`. The operator `½ sin 2β d/dβ + ½ (3 + cos 2β)` of (5.16) maps the mode of
frequency `ω` to `3/2` times itself plus `(ω + 1)/4` times the mode of frequency `ω + 2` minus
`(ω - 1)/4` times the mode of frequency `ω - 2`. So it maps a sum of `M` modes to a sum of
`M + 1` modes, and (5.16) holds for all `β` when the polar coefficients are the ones of (5.18)
or (5.19). Conversely modes of distinct frequencies are independent on every interval, so (5.16)
on an interval forces these coefficients. The map from the radial column to the pair of columns
is linear and injective, and by the two directions its range is the set of the pairs for which
(5.16) holds. With (5.13) and the independence of the zonal harmonics, (5.16) for every mode is
the same as `div = 0` for the truncated field.

The residual of the profile equation is quadratic in the velocity, so its value at
`(Ū + δU, P̄ + δP)` is its value at `(Ū, P̄)` plus the linearized operator applied to
`(δU, δP)` plus `δU · ∇δU`. Equation (5.21) drops the last term. If the residual
`w - λ v` of the eigenvalue equation is orthogonal to `v`, then `λ = ⟪w, v⟫ / ⟪v, v⟫`.

## Main results

* `radialDivergence_sin_add` (all real frequencies and phases): the operator of (5.16) on one
  mode.
* `radialSeries_oddSine`, `radialSeries_oddCosine`, `radialSeries_evenSine` (all coefficient
  sequences): the three expansions of p. 55. `abs_sin_odd_sub_neg_one_pow_le` (all `m`, `β`):
  `sin ((2m - 1) β) = (-1)^(m-1) + O((π/2 - β)²)` with the constant, and
  `abs_oddSineEvaluation_sub_le` (every column): the same for the truncated sum.
* `radialDivergence_radialSeries` (every admissible family, all `β`): the polar coefficients of
  (5.18) and (5.19) satisfy (5.16).
* `radialSeries_divergenceFree_iff`, `radialSeries_polarRelation_iff` (every admissible family,
  every interval): (5.16) on an interval holds if and only if the polar coefficients are the printed
  ones. `radialSeries_oddFamily_iff` (every phase: (5.18) at the phase `0`, the first line of (5.19)
  at `π/2`) and `radialSeries_evenFamily_iff`: the three cases as printed.
* `polarColumn`, `columnReconstruction`, `arrayReconstruction` (construction): the linear
  reconstruction maps. `columnReconstruction_injective`, `mem_range_columnReconstruction_iff`,
  `polarColumn_eq_iff`, `columnReconstructionEquiv`, `arrayReconstruction_injective`,
  `mem_range_arrayReconstruction_iff`, `arrayReconstructionEquiv`: injectivity, the range, and
  the linear isomorphism onto the range.
* `truncatedField_divergenceFree_iff` (all truncations, all finite sets of modes with distinct
  degrees, every `C¹` swirl): the truncated field is divergence free off the axis if and only if
  every pair of columns is in the range of the reconstruction map.
  `profile_divergenceFree_iff`, `eigenfunction_divergenceFree_iff`: the two fields of (5.15).
* `polarCoefficients_eq_neg_polarColumn`, `eigenPolarCoefficients_eq_neg_polarColumn`,
  `candidate_mem_range_columnReconstruction` (every stored array): the coefficients that level 8
  computes are minus the `B^X` of the paper, the sign of the polar basis.
* `residual_add` (all fields `C²` at the point, every dimension), `frameCoords_residual_add`: the
  exact identity behind (5.21).
* `eigenvalue_eq_quotient_iff`, `eigenvalue_update` (all real inner product spaces),
  `integral_residual_inner_eq_zero_iff` (all integrable pairings): the eigenvalue is determined
  by the orthogonality of the residual.

## Relations

Uses `divergenceFree_iff`, `physicalRadial_divergence_iff`, `physicalRadial_divergence_iff_at_tan`,
`physicalRadial`, `injOn_two_mul`, `injOn_two_mul_sub_one` of `Harmonics`,
`PDE.Analysis.eq_of_sum_mul_sin_add_eq` (independence of trigonometric modes), `radialDivergence`,
`oddSineEvaluation`, `polarCoefficients`, `modal_divergence_eq_zero` of level 8 and their
`Eigenpair` versions,
`NavierStokes.stationaryVelocityOperator_add_smul` and `PDE.gradient_add_of_differentiableAt` of
PDEAtlas, and `frameCoords_eq_momentumSph`, `eigenvalue_problem`,
`advectiveDerivative_eq_vecMul_gradientSph` of `WeakForms` and `AppendixD`. The three lemmas
`radialDivergence_oddSineMode`, `Eigenpair.radialDivergence_oddCosineMode`,
`Eigenpair.radialDivergence_evenSineMode` of level 8 are `radialDivergence_sin_add` at three
frequencies. Level 8 proves that its stored candidate is divergence free
(`CandidateCoefficients.divergence_cartesianVelocity`), even and axisymmetric
(`isEvenAxisymmetric_cartesianVelocity`) and has the far field of Assumption 1
(`hasSymbolDecay_cartesianVelocity_sub_farField`); `candidate_mem_range_columnReconstruction` says
that this candidate is in the range of the reconstruction map.

## What stays open

The following parts of the paper make no mathematical claim and have no counterpart in Lean.
They are the provenance of the stored coefficients. Section 5.7: the grid
`β_j = jπ/(2M)`, `θ_k = kπ/(2L)`, the discrete Fourier transforms, the change of basis to
`Y_{2l}` and the remark that the deviations are small. (5.20): the ansatz for the correction
`δU`, which is a field of the form `truncatedProfile`. (5.22): the least squares problem and the
conjugate gradient method. Section 5.8: the four stages `(Ū_n, P̄_n)`, `(Ū^tr, P̄^tr)`,
`(Ū^df, P̄^df)`, `(Ū^(k), P̄^(k))`, the choices `A_0 (θ) = (0, 0, 0.1 sin θ)` and `γ_λ = 0.1`,
Algorithm 1 and Figures 1 to 4.

The paper does not print the quotient for `λ`; it says that "the residue is orthogonal to `v̄`
and `λ̄` is uniquely determined given `v̄`" (p. 57). The swirl is not expanded here: the
theorems hold for every `C¹` swirl, because the divergence of (5.13) does not contain it. The
field-level theorem has the modes indexed by a finite set of natural numbers; the array map
`arrayReconstruction` is stated for an arbitrary index type and is linked to the field column by
column. The remark that the expansion (5.17) "lacks smoothness at the origin" (p. 55) is not
formalized. The spherical form of (5.21) is stated for the sum of the two Cartesian fields; that
this sum is the field of the summed components is not proved.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.Construction

open MeasureTheory Set
open PDE.Common PDE.Analysis.SpecialFunctions PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open NavierStokes.SpectralProfile
open scoped RealInnerProductSpace Matrix

/-! ### The operator of (5.16) on one mode -/

/-- **The operator of (5.16) on one trigonometric mode.** For every real frequency `ω`, every
phase `δ` and every `β`, the operator `f ↦ ½ sin 2β f' + ½ (3 + cos 2β) f` of (5.16)
(arXiv:2509.25116v3, p. 55), which level 8 calls `radialDivergence`, maps `sin (ω β + δ)` to
`3/2 sin (ω β + δ) + (ω + 1)/4 sin ((ω + 2) β + δ) - (ω - 1)/4 sin ((ω - 2) β + δ)`.

This is why (5.16) needs "one more Fourier mode in `β`" for the polar coefficient (p. 55). The
proof is the addition formula for `sin ((ω ± 2) β + δ)`. -/
theorem radialDivergence_sin_add (ω δ β : ℝ) :
    radialDivergence (fun t ↦ Real.sin (ω * t + δ)) β =
      3 / 2 * Real.sin (ω * β + δ) + (ω + 1) / 4 * Real.sin ((ω + 2) * β + δ) -
        (ω - 1) / 4 * Real.sin ((ω - 2) * β + δ) := by
  have hd := (((hasDerivAt_id β).const_mul ω).add_const δ).sin
  simp only [id_eq, mul_one] at hd
  rw [radialDivergence, hd.deriv,
    show (ω + 2) * β + δ = ω * β + δ + 2 * β by ring,
    show (ω - 2) * β + δ = ω * β + δ - 2 * β by ring,
    Real.sin_add (ω * β + δ) (2 * β), Real.sin_sub (ω * β + δ) (2 * β)]
  ring

/-- The left side of (5.16) in terms of `radialDivergence`: for all functions `f`, `g` and all
`μ`, `β`, `radialDivergence f β - μ g β` is
`½ sin 2β f' (β) + ½ (3 + cos 2β) f (β) - μ g (β)`. -/
theorem radialDivergence_sub_eq (f g : ℝ → ℝ) (μ β : ℝ) :
    radialDivergence f β - μ * g β =
      1 / 2 * Real.sin (2 * β) * deriv f β + 1 / 2 * (3 + Real.cos (2 * β)) * f β -
        μ * g β := by
  rw [radialDivergence]
  ring

/-! ### The radial modes of (5.17) and of p. 55 -/

/-- The radial mode of index `m` of the family with offset `a` and phase `δ`:
`sin ((2m + a) β + δ)`. The three bases of p. 55 are `(a, δ) = (-1, 0)`, the sines
`sin ((2m - 1) β)` of (5.17); `(-1, π/2)`, the cosines `cos ((2m - 1) β)` of the eigenfunction
for `l = 1`; and `(0, 0)`, the sines `sin (2mβ)` of the eigenfunction for `l ≥ 2`. -/
def compactifiedMode (a δ : ℝ) (m : ℕ) (β : ℝ) : ℝ :=
  Real.sin ((2 * (m : ℝ) + a) * β + δ)

/-- The family `(-1, 0)` is `sin ((2m - 1) β)`, the basis of (5.17). -/
theorem compactifiedMode_oddSine (m : ℕ) (β : ℝ) :
    compactifiedMode (-1) 0 m β = Real.sin ((2 * (m : ℝ) - 1) * β) := by
  rw [compactifiedMode]
  congr 1
  ring

/-- The family `(-1, π/2)` is `cos ((2m - 1) β)`, the basis of the eigenfunction for `l = 1`
(p. 55). -/
theorem compactifiedMode_oddCosine (m : ℕ) (β : ℝ) :
    compactifiedMode (-1) (Real.pi / 2) m β = Real.cos ((2 * (m : ℝ) - 1) * β) := by
  rw [compactifiedMode, Real.sin_add_pi_div_two]
  congr 1

/-- The family `(0, 0)` is `sin (2mβ)`, the basis of the eigenfunction for `l ≥ 2` (p. 55). -/
theorem compactifiedMode_evenSine (m : ℕ) (β : ℝ) :
    compactifiedMode 0 0 m β = Real.sin (2 * (m : ℝ) * β) := by
  rw [compactifiedMode]
  congr 1
  ring

/-- The derivative of a radial mode. -/
theorem hasDerivAt_compactifiedMode (a δ : ℝ) (m : ℕ) (β : ℝ) :
    HasDerivAt (compactifiedMode a δ m)
      (Real.cos ((2 * (m : ℝ) + a) * β + δ) * (2 * (m : ℝ) + a)) β := by
  have hd := (((hasDerivAt_id β).const_mul (2 * (m : ℝ) + a)).add_const δ).sin
  simp only [id_eq, mul_one] at hd
  exact hd

/-- A radial mode is smooth of every order. -/
theorem contDiff_compactifiedMode (a δ : ℝ) (m : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (compactifiedMode a δ m) := by
  have h : ContDiff ℝ n fun β : ℝ ↦ Real.sin ((2 * (m : ℝ) + a) * β + δ) :=
    ((contDiff_const.mul contDiff_id).add contDiff_const).sin
  exact h

/-- **The stencil of one mode.** For every family, every index `m` and every `β`, the operator of
(5.16) maps the mode of index `m + 1` to `3/2` times itself plus `(2 (m + 1) + a + 1)/4` times
the mode of index `m + 2` minus `(2 (m + 1) + a - 1)/4` times the mode of index `m`. This is
`radialDivergence_sin_add` at the frequency `2 (m + 1) + a`. -/
theorem radialDivergence_compactifiedMode (a δ : ℝ) (m : ℕ) (β : ℝ) :
    radialDivergence (compactifiedMode a δ (m + 1)) β =
      3 / 2 * compactifiedMode a δ (m + 1) β +
        (2 * ((m : ℝ) + 1) + a + 1) / 4 * compactifiedMode a δ (m + 1 + 1) β -
        (2 * ((m : ℝ) + 1) + a - 1) / 4 * compactifiedMode a δ m β := by
  have hfun : compactifiedMode a δ (m + 1) =
      fun t ↦ Real.sin ((2 * ((m : ℝ) + 1) + a) * t + δ) := by
    funext t
    rw [compactifiedMode, Nat.cast_add, Nat.cast_one]
  have e1 : compactifiedMode a δ (m + 1) β = Real.sin ((2 * ((m : ℝ) + 1) + a) * β + δ) := by
    rw [compactifiedMode, Nat.cast_add, Nat.cast_one]
  have e2 : compactifiedMode a δ (m + 1 + 1) β =
      Real.sin ((2 * ((m : ℝ) + 1) + a + 2) * β + δ) := by
    rw [compactifiedMode, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    congr 1
    ring
  have e3 : compactifiedMode a δ m β = Real.sin ((2 * ((m : ℝ) + 1) + a - 2) * β + δ) := by
    rw [compactifiedMode]
    congr 1
    ring
  rw [e1, e2, e3, hfun]
  exact radialDivergence_sin_add (2 * ((m : ℝ) + 1) + a) δ β

/-- A family of radial modes is admissible for the stencil of (5.16) when the frequency `2 + a`
of its first mode is positive and the mode of index `0` drops out of the stencil of the first
mode. The three families of the paper are admissible (`isRadialFamily_neg_one`,
`isRadialFamily_zero_zero`). -/
structure IsRadialFamily (a δ : ℝ) : Prop where
  /-- The frequency of the first mode is positive. -/
  pos : 0 < 2 + a
  /-- The mode of index `0` does not enter: its factor `(a + 1) / 4` or the mode vanishes. -/
  ghost : ∀ β : ℝ, (a + 1) * compactifiedMode a δ 0 β = 0

/-- The families with offset `-1` are admissible for every phase: the sines `sin ((2m - 1) β)`
of (5.17) (`δ = 0`) and the cosines `cos ((2m - 1) β)` of the eigenfunction for `l = 1`
(`δ = π/2`). The lower neighbour of the first mode has the factor `(m - 1)/2 = 0`. -/
theorem isRadialFamily_neg_one (δ : ℝ) : IsRadialFamily (-1) δ where
  pos := by norm_num
  ghost β := by
    have h : ((-1 : ℝ) + 1) = 0 := by norm_num
    rw [h, zero_mul]

/-- The family `sin (2mβ)` of the eigenfunction for `l ≥ 2` is admissible: the lower neighbour
of the first mode is `sin 0 = 0`. -/
theorem isRadialFamily_zero_zero : IsRadialFamily 0 0 where
  pos := by norm_num
  ghost β := by
    have h : (2 * ((0 : ℕ) : ℝ) + 0) * β + 0 = 0 := by
      rw [Nat.cast_zero]
      ring
    rw [compactifiedMode, h, Real.sin_zero, mul_zero]

/-! ### The truncated series -/

/-- The truncated radial series `∑_{m=1}^{M} B_m sin ((2m + a) β + δ)` of a coefficient
sequence `B`, in the indices of the paper: the term `k` of the sum is the mode `m = k + 1`. -/
def radialSeries (a δ : ℝ) (M : ℕ) (B : ℕ → ℝ) (β : ℝ) : ℝ :=
  ∑ k ∈ Finset.range M, B (k + 1) * compactifiedMode a δ (k + 1) β

/-- **(5.17), p. 55.** "`Û_l^Y (β) = ∑_{m=1}^{M} B^{U,Y}_{m,l} sin ((2m - 1) β)`,
`Û_l^X (β) = ∑_{m=1}^{M+1} B^{U,X}_{m,l} sin ((2m - 1) β)`."

For every truncation `M` and every coefficient sequence, the series of the family `(-1, 0)` is
the printed sum; the term `k` is the mode `m = k + 1`. -/
theorem radialSeries_oddSine (M : ℕ) (B : ℕ → ℝ) (β : ℝ) :
    radialSeries (-1) 0 M B β =
      ∑ k ∈ Finset.range M, B (k + 1) * Real.sin ((2 * ((k + 1 : ℕ) : ℝ) - 1) * β) := by
  rw [radialSeries]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [compactifiedMode_oddSine]

/-- **The expansion of the eigenfunction for `l = 1`, p. 55.**
"`v̂_1^Y (β) = ∑_{m=1}^{M} B^{v,Y}_{m,1} cos ((2m - 1) β)`", and the same with `M + 1` terms for
`v̂_1^X`. The series of the family `(-1, π/2)` is the printed sum. -/
theorem radialSeries_oddCosine (M : ℕ) (B : ℕ → ℝ) (β : ℝ) :
    radialSeries (-1) (Real.pi / 2) M B β =
      ∑ k ∈ Finset.range M, B (k + 1) * Real.cos ((2 * ((k + 1 : ℕ) : ℝ) - 1) * β) := by
  rw [radialSeries]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [compactifiedMode_oddCosine]

/-- **The expansion of the eigenfunction for `l ≥ 2`, p. 55.**
"`v̂_l^Y (β) = ∑_{m=1}^{M} B^{v,Y}_{m,l} sin (2mβ)`", and the same with `M + 1` terms for
`v̂_l^X`. The series of the family `(0, 0)` is the printed sum. -/
theorem radialSeries_evenSine (M : ℕ) (B : ℕ → ℝ) (β : ℝ) :
    radialSeries 0 0 M B β =
      ∑ k ∈ Finset.range M, B (k + 1) * Real.sin (2 * ((k + 1 : ℕ) : ℝ) * β) := by
  rw [radialSeries]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [compactifiedMode_evenSine]

/-- A truncated radial series is smooth of every order. -/
theorem contDiff_radialSeries (a δ : ℝ) (M : ℕ) (B : ℕ → ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (radialSeries a δ M B) := by
  have h : ContDiff ℝ n fun β : ℝ ↦
      ∑ k ∈ Finset.range M, B (k + 1) * compactifiedMode a δ (k + 1) β :=
    ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_compactifiedMode a δ (k + 1))
  exact h

/-- The operator of (5.16) acts on a truncated series term by term. -/
theorem radialDivergence_radialSeries_eq_sum (a δ : ℝ) (M : ℕ) (B : ℕ → ℝ) (β : ℝ) :
    radialDivergence (radialSeries a δ M B) β =
      ∑ k ∈ Finset.range M, B (k + 1) * radialDivergence (compactifiedMode a δ (k + 1)) β := by
  have hd : deriv (radialSeries a δ M B) β =
      ∑ k ∈ Finset.range M, B (k + 1) * deriv (compactifiedMode a δ (k + 1)) β := by
    have h := HasDerivAt.fun_sum (u := Finset.range M) fun k _ ↦
      ((hasDerivAt_compactifiedMode a δ (k + 1) β).differentiableAt.hasDerivAt).const_mul
        (B (k + 1))
    exact h.deriv
  rw [radialDivergence, hd, radialSeries, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [radialDivergence]
  ring

/-! ### (5.18) and (5.19): the polar coefficients -/

/-- **The right side of (5.18) and (5.19), p. 55**, for the family with offset `a`:
`-(1/μ) ((2m + a + 1)/4 · B_{m+1} - 3/2 · B_m - (2m + a - 1)/4 · B_{m-1})`. For `a = -1` the
factors are `m/2` and `(m - 1)/2` (`polarRelation_oddFamily`), for `a = 0` they are
`(2m + 1)/4` and `(2m - 1)/4` (`polarRelation_evenFamily`). -/
def polarRelation (a μ : ℝ) (B : ℕ → ℝ) (m : ℕ) : ℝ :=
  -(1 / μ) * ((2 * (m : ℝ) + a + 1) / 4 * B (m + 1) - 3 / 2 * B m -
    (2 * (m : ℝ) + a - 1) / 4 * B (m - 1))

/-- The right side of (5.18) and of the first line of (5.19), as printed:
"`-(1/μ) (m/2 · B_{m+1} - 3/2 · B_m - (m - 1)/2 · B_{m-1})`". -/
theorem polarRelation_oddFamily (μ : ℝ) (B : ℕ → ℝ) (m : ℕ) :
    polarRelation (-1) μ B m =
      -(1 / μ) * ((m : ℝ) / 2 * B (m + 1) - 3 / 2 * B m - ((m : ℝ) - 1) / 2 * B (m - 1)) := by
  rw [polarRelation]
  ring

/-- The right side of the second line of (5.19), as printed:
"`-(1/μ) ((2m + 1)/4 · B_{m+1} - 3/2 · B_m - (2m - 1)/4 · B_{m-1})`". -/
theorem polarRelation_evenFamily (μ : ℝ) (B : ℕ → ℝ) (m : ℕ) :
    polarRelation 0 μ B m =
      -(1 / μ) * ((2 * (m : ℝ) + 1) / 4 * B (m + 1) - 3 / 2 * B m -
        (2 * (m : ℝ) - 1) / 4 * B (m - 1)) := by
  rw [polarRelation]
  ring

/-- **The relations (5.18) and (5.19) enforce (5.16), p. 55.** "Substituting these into the
divergence-free constraint (5.16) yields the algebraic relations", "with boundary conditions
`B^{U,Y}_{0,l} = B^{U,Y}_{M+1,l} = B^{U,Y}_{M+2,l} = 0`".

Let `B` be a coefficient sequence with `B 0 = B (M + 1) = B (M + 2) = 0`, `μ ≠ 0`, and let the
mode of index `0` drop out at `β` (`IsRadialFamily.ghost`). Then at `β` the operator of (5.16)
maps the series of `B` with `M` terms to `μ` times the series with `M + 1` terms whose
coefficients are the right sides of (5.18) or (5.19). So (5.16) holds at `β` for the pair
`Û^Y`, `Û^X` with these coefficients.

The proof applies the stencil of one mode to every term and shifts the index in the two
neighbour sums; the three boundary conditions remove the terms that fall outside. -/
theorem radialDivergence_radialSeries {a δ : ℝ} (M : ℕ) {B : ℕ → ℝ} (h0 : B 0 = 0)
    (hM1 : B (M + 1) = 0) (hM2 : B (M + 1 + 1) = 0) {β : ℝ}
    (hghost : (a + 1) * compactifiedMode a δ 0 β = 0) {μ : ℝ} (hμ : μ ≠ 0) :
    radialDivergence (radialSeries a δ M B) β =
      μ * radialSeries a δ (M + 1) (polarRelation a μ B) β := by
  have hμi : μ * (1 / μ) = 1 := mul_one_div_cancel hμ
  -- `μ` times the right side of (5.18) is the coefficient of the mode `k + 1`
  have hcoeff (k : ℕ) : μ * polarRelation a μ B (k + 1) =
      3 / 2 * B (k + 1) + (2 * ((k : ℝ) + 1) + a - 1) / 4 * B k -
        (2 * ((k : ℝ) + 1) + a + 1) / 4 * B (k + 1 + 1) := by
    rw [polarRelation, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    linear_combination (-((2 * ((k : ℝ) + 1) + a + 1) / 4 * B (k + 1 + 1) -
      3 / 2 * B (k + 1) - (2 * ((k : ℝ) + 1) + a - 1) / 4 * B k)) * hμi
  -- the diagonal sum gains the term `M + 1`, which vanishes
  have h1 : ∑ k ∈ Finset.range M, 3 / 2 * B (k + 1) * compactifiedMode a δ (k + 1) β =
      ∑ k ∈ Finset.range (M + 1), 3 / 2 * B (k + 1) * compactifiedMode a δ (k + 1) β := by
    rw [Finset.sum_range_succ, hM1, mul_zero, zero_mul, add_zero]
  -- the upper neighbours, with the index shifted up; the new first term has `B 0 = 0`
  have h2 : ∑ k ∈ Finset.range M,
        (2 * ((k : ℝ) + 1) + a + 1) / 4 * B (k + 1) * compactifiedMode a δ (k + 1 + 1) β =
      ∑ k ∈ Finset.range (M + 1),
        (2 * ((k : ℝ) + 1) + a - 1) / 4 * B k * compactifiedMode a δ (k + 1) β := by
    rw [Finset.sum_range_succ', h0, mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.cast_add, Nat.cast_one]
    ring
  -- the lower neighbours, with the index shifted down; the mode of index `0` drops out
  have h3 : ∑ k ∈ Finset.range M,
        (2 * ((k : ℝ) + 1) + a - 1) / 4 * B (k + 1) * compactifiedMode a δ k β =
      ∑ k ∈ Finset.range (M + 1),
        (2 * ((k : ℝ) + 1) + a + 1) / 4 * B (k + 1 + 1) * compactifiedMode a δ (k + 1) β := by
    have hext : ∑ k ∈ Finset.range (M + 1 + 1),
          (2 * ((k : ℝ) + 1) + a - 1) / 4 * B (k + 1) * compactifiedMode a δ k β =
        ∑ k ∈ Finset.range M,
          (2 * ((k : ℝ) + 1) + a - 1) / 4 * B (k + 1) * compactifiedMode a δ k β := by
      simp only [Finset.sum_range_succ, hM1, hM2, mul_zero, zero_mul, add_zero]
    have hg : (2 * (((0 : ℕ) : ℝ) + 1) + a - 1) / 4 * B (0 + 1) *
        compactifiedMode a δ 0 β = 0 := by
      rw [Nat.cast_zero]
      linear_combination (B (0 + 1) / 4) * hghost
    rw [← hext, Finset.sum_range_succ' _ (M + 1), hg, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.cast_add, Nat.cast_one]
    ring
  calc radialDivergence (radialSeries a δ M B) β
      = ∑ k ∈ Finset.range M,
          B (k + 1) * radialDivergence (compactifiedMode a δ (k + 1)) β :=
        radialDivergence_radialSeries_eq_sum a δ M B β
    _ = ∑ k ∈ Finset.range M, 3 / 2 * B (k + 1) * compactifiedMode a δ (k + 1) β +
          ∑ k ∈ Finset.range M,
            (2 * ((k : ℝ) + 1) + a + 1) / 4 * B (k + 1) * compactifiedMode a δ (k + 1 + 1) β -
          ∑ k ∈ Finset.range M,
            (2 * ((k : ℝ) + 1) + a - 1) / 4 * B (k + 1) * compactifiedMode a δ k β := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [radialDivergence_compactifiedMode]
        ring
    _ = ∑ k ∈ Finset.range (M + 1), 3 / 2 * B (k + 1) * compactifiedMode a δ (k + 1) β +
          ∑ k ∈ Finset.range (M + 1),
            (2 * ((k : ℝ) + 1) + a - 1) / 4 * B k * compactifiedMode a δ (k + 1) β -
          ∑ k ∈ Finset.range (M + 1),
            (2 * ((k : ℝ) + 1) + a + 1) / 4 * B (k + 1 + 1) *
              compactifiedMode a δ (k + 1) β := by
        rw [h1, h2, h3]
    _ = μ * radialSeries a δ (M + 1) (polarRelation a μ B) β := by
        rw [radialSeries, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        linear_combination (-(compactifiedMode a δ (k + 1) β)) * hcoeff k

/-- **(5.16) on an interval forces the relations (5.18) and (5.19).** Let the family be
admissible, `μ ≠ 0`, and let `B^Y` satisfy the boundary conditions
`B^Y_0 = B^Y_{M+1} = B^Y_{M+2} = 0`. For every coefficient sequence `B^X` and every nonempty
open interval: (5.16), in the form `radialDivergence Û^Y - μ Û^X = 0`, holds at every `β` of
the interval if and only if `B^X_m` is the right side of (5.18) or (5.19) for `1 ≤ m ≤ M + 1`
(here `m = k + 1`, `k < M + 1`).

The direction from the relations to (5.16) is `radialDivergence_radialSeries` and holds at every
`β`. For the converse both sides of (5.16) are sums of the `M + 1` modes, and modes of distinct
positive frequencies are independent on every interval
(`PDE.Analysis.eq_of_sum_mul_sin_add_eq`). -/
theorem radialSeries_divergenceFree_iff {a δ : ℝ} (hfam : IsRadialFamily a δ) (M : ℕ) {μ : ℝ}
    (hμ : μ ≠ 0) {BY : ℕ → ℝ} (h0 : BY 0 = 0) (hM1 : BY (M + 1) = 0)
    (hM2 : BY (M + 1 + 1) = 0) (BX : ℕ → ℝ) {β₀ β₁ : ℝ} (hβ : β₀ < β₁) :
    (∀ β ∈ Ioo β₀ β₁, radialDivergence (radialSeries a δ M BY) β -
        μ * radialSeries a δ (M + 1) BX β = 0) ↔
      ∀ k < M + 1, BX (k + 1) = polarRelation a μ BY (k + 1) := by
  constructor
  · intro h
    have hω : StrictMono fun k : ℕ ↦ 2 * ((k + 1 : ℕ) : ℝ) + a := by
      intro i j hij
      have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
      change 2 * ((i + 1 : ℕ) : ℝ) + a < 2 * ((j + 1 : ℕ) : ℝ) + a
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
      linarith
    have hω0 : 0 < (fun k : ℕ ↦ 2 * ((k + 1 : ℕ) : ℝ) + a) 0 := by
      change 0 < 2 * ((0 + 1 : ℕ) : ℝ) + a
      rw [Nat.cast_add, Nat.cast_zero, Nat.cast_one]
      linarith [hfam.pos]
    have hsum : ∀ β ∈ Ioo β₀ β₁,
        ∑ k ∈ Finset.range (M + 1),
            BX (k + 1) * Real.sin ((2 * ((k + 1 : ℕ) : ℝ) + a) * β + δ) =
          ∑ k ∈ Finset.range (M + 1),
            polarRelation a μ BY (k + 1) *
              Real.sin ((2 * ((k + 1 : ℕ) : ℝ) + a) * β + δ) := by
      intro β hβ'
      have h1 := h β hβ'
      rw [radialDivergence_radialSeries M h0 hM1 hM2 (hfam.ghost β) hμ, ← mul_sub] at h1
      exact (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hμ)).symm
    exact PDE.Analysis.eq_of_sum_mul_sin_add_eq hω hω0 δ (M + 1) hβ
      (c := fun k ↦ BX (k + 1)) (d := fun k ↦ polarRelation a μ BY (k + 1)) hsum
  · intro h β _
    have hX : radialSeries a δ (M + 1) BX β =
        radialSeries a δ (M + 1) (polarRelation a μ BY) β := by
      rw [radialSeries, radialSeries]
      exact Finset.sum_congr rfl fun k hk ↦ by rw [h k (Finset.mem_range.mp hk)]
    rw [hX, radialDivergence_radialSeries M h0 hM1 hM2 (hfam.ghost β) hμ, sub_self]

/-- **(5.16) for the truncated series, in the indices of the paper.** Let the family be
admissible, `μ ≠ 0`, and `B^Y_0 = B^Y_{M+1} = B^Y_{M+2} = 0`. For every `B^X` and every nonempty
open interval,
`½ sin 2β d/dβ Û^Y + ½ (3 + cos 2β) Û^Y - μ Û^X = 0` holds on the interval if and only if
`B^X_m = polarRelation a μ B^Y m` for every `1 ≤ m ≤ M + 1`. This is
`radialSeries_divergenceFree_iff` with the left side of (5.16) written out. -/
theorem radialSeries_polarRelation_iff {a δ : ℝ} (hfam : IsRadialFamily a δ) (M : ℕ) {μ : ℝ}
    (hμ : μ ≠ 0) {BY : ℕ → ℝ} (h0 : BY 0 = 0) (hM1 : BY (M + 1) = 0)
    (hM2 : BY (M + 1 + 1) = 0) (BX : ℕ → ℝ) {β₀ β₁ : ℝ} (hβ : β₀ < β₁) :
    (∀ β ∈ Ioo β₀ β₁,
        1 / 2 * Real.sin (2 * β) * deriv (radialSeries a δ M BY) β +
          1 / 2 * (3 + Real.cos (2 * β)) * radialSeries a δ M BY β -
          μ * radialSeries a δ (M + 1) BX β = 0) ↔
      ∀ m, 1 ≤ m → m ≤ M + 1 → BX m = polarRelation a μ BY m := by
  have hconv : (∀ β ∈ Ioo β₀ β₁,
        1 / 2 * Real.sin (2 * β) * deriv (radialSeries a δ M BY) β +
          1 / 2 * (3 + Real.cos (2 * β)) * radialSeries a δ M BY β -
          μ * radialSeries a δ (M + 1) BX β = 0) ↔
      ∀ β ∈ Ioo β₀ β₁, radialDivergence (radialSeries a δ M BY) β -
        μ * radialSeries a δ (M + 1) BX β = 0 :=
    forall₂_congr fun β _ ↦ by
      rw [radialDivergence_sub_eq (radialSeries a δ M BY) (radialSeries a δ (M + 1) BX) μ β]
  refine hconv.trans ((radialSeries_divergenceFree_iff hfam M hμ h0 hM1 hM2 BX hβ).trans ?_)
  constructor
  · intro h m h1 hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact h k (by omega)
  · intro h k hk
    exact h (k + 1) (by omega) (by omega)

/-- **(5.18) and the first line of (5.19), p. 55.** "`B^{U,X}_{m,l} = -(1/μ_{2l})
(m/2 · B^{U,Y}_{m+1,l} - 3/2 · B^{U,Y}_{m,l} - (m - 1)/2 · B^{U,Y}_{m-1,l})`, with boundary
conditions `B^{U,Y}_{0,l} = B^{U,Y}_{M+1,l} = B^{U,Y}_{M+2,l} = 0`", and the same relation for
`B^{v,X}_{m,1}` with `μ_{2l-1}`.

The two displays are one statement about the family `sin ((2m - 1) β + δ)`. For `δ = 0` these
are the sines of the expansions (5.17) of the profile, and the statement is (5.18). For
`δ = π/2` they are the cosines of the expansions of `v̂_1^Y`, `v̂_1^X`, and the statement is the
first line of (5.19).

Let `μ ≠ 0` and let `B^Y` satisfy the boundary conditions. For the expansions with coefficients
`B^Y` and `B^X`, the constraint (5.16) holds on a nonempty open interval of `β` if and only if
`B^X_m` is the printed expression for every `1 ≤ m ≤ M + 1`. So the relations are sufficient,
which the paper states, and necessary. -/
theorem radialSeries_oddFamily_iff (δ : ℝ) (M : ℕ) {μ : ℝ} (hμ : μ ≠ 0) {BY : ℕ → ℝ} (h0 : BY 0 = 0)
    (hM1 : BY (M + 1) = 0) (hM2 : BY (M + 1 + 1) = 0) (BX : ℕ → ℝ) {β₀ β₁ : ℝ}
    (hβ : β₀ < β₁) :
    (∀ β ∈ Ioo β₀ β₁,
        1 / 2 * Real.sin (2 * β) * deriv (radialSeries (-1) δ M BY) β +
          1 / 2 * (3 + Real.cos (2 * β)) * radialSeries (-1) δ M BY β -
          μ * radialSeries (-1) δ (M + 1) BX β = 0) ↔
      ∀ m, 1 ≤ m → m ≤ M + 1 → BX m =
        -(1 / μ) * ((m : ℝ) / 2 * BY (m + 1) - 3 / 2 * BY m -
          ((m : ℝ) - 1) / 2 * BY (m - 1)) := by
  refine (radialSeries_polarRelation_iff (isRadialFamily_neg_one δ) M hμ h0 hM1 hM2 BX hβ).trans ?_
  refine forall_congr' fun m ↦ ?_
  rw [polarRelation_oddFamily]

/-- **(5.19), second line, p. 55.** "`B^{v,X}_{m,l} = -(1/μ_{2l-1}) ((2m + 1)/4 ·
B^{v,Y}_{m+1,l} - 3/2 · B^{v,Y}_{m,l} - (2m - 1)/4 · B^{v,Y}_{m-1,l})`", for the expansions of
`v̂_l^Y`, `v̂_l^X` in `sin (2mβ)`, `l ≥ 2`.

Let `μ ≠ 0` and let `B^Y` satisfy the boundary conditions. The constraint (5.16) holds on a
nonempty open interval if and only if `B^X_m` is the printed expression for `1 ≤ m ≤ M + 1`. -/
theorem radialSeries_evenFamily_iff (M : ℕ) {μ : ℝ} (hμ : μ ≠ 0) {BY : ℕ → ℝ} (h0 : BY 0 = 0)
    (hM1 : BY (M + 1) = 0) (hM2 : BY (M + 1 + 1) = 0) (BX : ℕ → ℝ) {β₀ β₁ : ℝ}
    (hβ : β₀ < β₁) :
    (∀ β ∈ Ioo β₀ β₁,
        1 / 2 * Real.sin (2 * β) * deriv (radialSeries 0 0 M BY) β +
          1 / 2 * (3 + Real.cos (2 * β)) * radialSeries 0 0 M BY β -
          μ * radialSeries 0 0 (M + 1) BX β = 0) ↔
      ∀ m, 1 ≤ m → m ≤ M + 1 → BX m =
        -(1 / μ) * ((2 * (m : ℝ) + 1) / 4 * BY (m + 1) - 3 / 2 * BY m -
          (2 * (m : ℝ) - 1) / 4 * BY (m - 1)) := by
  refine (radialSeries_polarRelation_iff isRadialFamily_zero_zero M hμ h0 hM1 hM2 BX hβ).trans ?_
  refine forall_congr' fun m ↦ ?_
  rw [polarRelation_evenFamily]

/-! ### The linear reconstruction map -/

/-- A coefficient column `c 0, ..., c (M - 1)` as a sequence in the indices of the paper:
`B 0 = 0`, `B (k + 1) = c k` for `k < M`, and `B m = 0` for `m > M`. These are the boundary
conditions `B_0 = B_{M+1} = B_{M+2} = 0` of p. 55. -/
def paperSeq {M : ℕ} (c : Fin M → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => if h : k < M then c ⟨k, h⟩ else 0

/-- The sequence of a column vanishes at the index `0`. -/
theorem paperSeq_zero {M : ℕ} (c : Fin M → ℝ) : paperSeq c 0 = 0 :=
  rfl

/-- The sequence of a column at a positive index. -/
theorem paperSeq_succ {M : ℕ} (c : Fin M → ℝ) (k : ℕ) :
    paperSeq c (k + 1) = if h : k < M then c ⟨k, h⟩ else 0 :=
  rfl

/-- The entry `k` of a column is the coefficient of index `k + 1` of the paper. -/
theorem paperSeq_succ_fin {M : ℕ} (c : Fin M → ℝ) (k : Fin M) :
    paperSeq c (k.val + 1) = c k := by
  rw [paperSeq_succ, dite_eq_left k.isLt]

/-- The sequence of a column vanishes beyond the index `M`. -/
theorem paperSeq_of_le {M : ℕ} (c : Fin M → ℝ) {k : ℕ} (hk : M ≤ k) :
    paperSeq c (k + 1) = 0 := by
  rw [paperSeq_succ, dite_eq_right (Nat.not_lt.mpr hk)]

/-- The sequence of a sum of columns. -/
theorem paperSeq_add {M : ℕ} (c d : Fin M → ℝ) (m : ℕ) :
    paperSeq (c + d) m = paperSeq c m + paperSeq d m := by
  cases m with
  | zero => exact (add_zero 0).symm
  | succ k =>
    by_cases h : k < M
    · simp only [paperSeq_succ, h, ↓reduceDIte, Pi.add_apply]
    · simp only [paperSeq_succ, h, ↓reduceDIte, add_zero]

/-- The sequence of a multiple of a column. -/
theorem paperSeq_smul {M : ℕ} (t : ℝ) (c : Fin M → ℝ) (m : ℕ) :
    paperSeq (t • c) m = t * paperSeq c m := by
  cases m with
  | zero => exact (mul_zero t).symm
  | succ k =>
    by_cases h : k < M
    · simp only [paperSeq_succ, h, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]
    · simp only [paperSeq_succ, h, ↓reduceDIte, mul_zero]

/-- **The polar column of (5.18) and (5.19), as a linear map.** The column `c` of the `M`
coefficients `B^Y_{1}, ..., B^Y_{M}` is sent to the column of the `M + 1` coefficients
`B^X_{1}, ..., B^X_{M+1}` that the relation of the family with offset `a` assigns: the entry `k`
is `polarRelation a μ B^Y (k + 1)`. -/
def polarColumn (a μ : ℝ) (M : ℕ) : (Fin M → ℝ) →ₗ[ℝ] (Fin (M + 1) → ℝ) where
  toFun c k := polarRelation a μ (paperSeq c) (k.val + 1)
  map_add' c d := by
    funext k
    simp only [Pi.add_apply, polarRelation, paperSeq_add]
    ring
  map_smul' t c := by
    funext k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, polarRelation, paperSeq_smul]
    ring

/-- The entries of the polar column. -/
theorem polarColumn_apply (a μ : ℝ) {M : ℕ} (c : Fin M → ℝ) (k : Fin (M + 1)) :
    polarColumn a μ M c k = polarRelation a μ (paperSeq c) (k.val + 1) :=
  rfl

/-- **The polar column is the only solution of (5.16).** Let the family be admissible and
`μ ≠ 0`. For a column `c` of `M` radial coefficients, a column `x` of `M + 1` polar coefficients
and a nonempty open interval: (5.16), in the form `radialDivergence Û^Y - μ Û^X = 0` with the
series of `c` and of `x`, holds on the interval if and only if `x = polarColumn a μ M c`. -/
theorem polarColumn_eq_iff {a δ : ℝ} (hfam : IsRadialFamily a δ) {μ : ℝ} (hμ : μ ≠ 0) {M : ℕ}
    (c : Fin M → ℝ) (x : Fin (M + 1) → ℝ) {β₀ β₁ : ℝ} (hβ : β₀ < β₁) :
    (∀ β ∈ Ioo β₀ β₁, radialDivergence (radialSeries a δ M (paperSeq c)) β -
        μ * radialSeries a δ (M + 1) (paperSeq x) β = 0) ↔
      x = polarColumn a μ M c := by
  refine (radialSeries_divergenceFree_iff hfam M hμ (BY := paperSeq c) (paperSeq_zero c)
    (paperSeq_of_le c le_rfl) (paperSeq_of_le c (Nat.le_add_right M 1)) (paperSeq x)
    hβ).trans ?_
  constructor
  · intro h
    funext k
    exact (paperSeq_succ_fin x k).symm.trans (h k.val k.isLt)
  · rintro rfl k hk
    exact paperSeq_succ_fin (polarColumn a μ M c) ⟨k, hk⟩

/-- **The reconstruction map of one mode, p. 56.** "We take the coefficients `B^{U,Y}`,
`B^{U,Z}` as independent variables, and define `B^{U,X}` by the divergence-free constraint
(5.18). This defines a linear reconstruction map from the space of free coefficients into the
truncated vector-field space."

For one mode `l` the free coefficients are the column `c` of `B^Y_{·,l}`, and the map sends `c`
to the pair `(c, polarColumn a μ M c)` of the columns `B^Y_{·,l}`, `B^X_{·,l}`. The swirl
coefficients `B^Z` are free and pass through unchanged, so they are not part of the map. -/
def columnReconstruction (a μ : ℝ) (M : ℕ) :
    (Fin M → ℝ) →ₗ[ℝ] (Fin M → ℝ) × (Fin (M + 1) → ℝ) :=
  LinearMap.prod LinearMap.id (polarColumn a μ M)

/-- The value of the reconstruction map of one mode. -/
theorem columnReconstruction_apply (a μ : ℝ) {M : ℕ} (c : Fin M → ℝ) :
    columnReconstruction a μ M c = (c, polarColumn a μ M c) :=
  rfl

/-- The reconstruction map of one mode is injective. -/
theorem columnReconstruction_injective (a μ : ℝ) (M : ℕ) :
    Function.Injective (columnReconstruction a μ M) :=
  fun _ _ h ↦ congrArg Prod.fst h

/-- A pair of columns is in the range of the reconstruction map of one mode exactly when its
polar column is the one of (5.18) or (5.19). -/
theorem mem_range_columnReconstruction_iff (a μ : ℝ) {M : ℕ}
    (p : (Fin M → ℝ) × (Fin (M + 1) → ℝ)) :
    p ∈ LinearMap.range (columnReconstruction a μ M) ↔ p.2 = polarColumn a μ M p.1 := by
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨c, rfl⟩
    rfl
  · intro h
    exact ⟨p.1, Prod.ext rfl h.symm⟩

/-- **The reconstruction map of one mode is a linear isomorphism onto its range**, and the range
is the set of the pairs of columns that satisfy (5.16) (`mem_range_columnReconstruction_iff`,
`polarColumn_eq_iff`). -/
def columnReconstructionEquiv (a μ : ℝ) (M : ℕ) :
    (Fin M → ℝ) ≃ₗ[ℝ] LinearMap.range (columnReconstruction a μ M) :=
  LinearEquiv.ofInjective (columnReconstruction a μ M) (columnReconstruction_injective a μ M)

/-- **The reconstruction map of all modes, p. 56.** The array of the free coefficients
`B^Y_{m,l}`, one column for every mode `l` of an index type `ι`, is sent to the array of the
pairs of columns `(B^Y_{·,l}, B^X_{·,l})`. The offset `a l` and the eigenvalue `μ l` belong to
the mode. -/
def arrayReconstruction {ι : Type*} (a μ : ι → ℝ) (M : ℕ) :
    (ι → Fin M → ℝ) →ₗ[ℝ] (ι → (Fin M → ℝ) × (Fin (M + 1) → ℝ)) where
  toFun B l := columnReconstruction (a l) (μ l) M (B l)
  map_add' B B' := by
    funext l
    simp only [Pi.add_apply, map_add]
  map_smul' t B := by
    funext l
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply]

/-- The value of the reconstruction map of all modes at the mode `l`. -/
theorem arrayReconstruction_apply {ι : Type*} (a μ : ι → ℝ) {M : ℕ} (B : ι → Fin M → ℝ)
    (l : ι) : arrayReconstruction a μ M B l = (B l, polarColumn (a l) (μ l) M (B l)) :=
  rfl

/-- The reconstruction map of all modes is injective. -/
theorem arrayReconstruction_injective {ι : Type*} (a μ : ι → ℝ) (M : ℕ) :
    Function.Injective (arrayReconstruction a μ M) := by
  intro B B' h
  funext l
  exact congrArg Prod.fst (congrFun h l)

/-- An array of pairs of columns is in the range of the reconstruction map of all modes exactly
when every pair is in the range of the reconstruction map of its mode. -/
theorem mem_range_arrayReconstruction_iff {ι : Type*} (a μ : ι → ℝ) {M : ℕ}
    (T : ι → (Fin M → ℝ) × (Fin (M + 1) → ℝ)) :
    T ∈ LinearMap.range (arrayReconstruction a μ M) ↔
      ∀ l, T l ∈ LinearMap.range (columnReconstruction (a l) (μ l) M) := by
  constructor
  · intro h l
    rw [LinearMap.mem_range] at h
    obtain ⟨B, rfl⟩ := h
    exact LinearMap.mem_range.mpr ⟨B l, rfl⟩
  · intro h
    rw [LinearMap.mem_range]
    refine ⟨fun l ↦ (T l).1, funext fun l ↦ ?_⟩
    have hl := (mem_range_columnReconstruction_iff (a l) (μ l) (T l)).mp (h l)
    exact Prod.ext rfl hl.symm

/-- **The reconstruction map is a linear isomorphism onto its range**, "the truncated exactly
divergence-free subspace" of p. 56: by `mem_range_arrayReconstruction_iff`,
`mem_range_columnReconstruction_iff` and `truncatedField_divergenceFree_iff` the range consists
of the coefficient arrays of the divergence-free truncated fields. -/
def arrayReconstructionEquiv {ι : Type*} (a μ : ι → ℝ) (M : ℕ) :
    (ι → Fin M → ℝ) ≃ₗ[ℝ] LinearMap.range (arrayReconstruction a μ M) :=
  LinearEquiv.ofInjective (arrayReconstruction a μ M) (arrayReconstruction_injective a μ M)

/-! ### The truncated field is divergence free exactly on the range -/

/-- The physical radial factor of a smooth function is smooth. -/
theorem contDiff_physicalRadial (κ : ℝ) {g : ℝ → ℝ} {n : WithTop ℕ∞} (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (physicalRadial κ g) := by
  have harc : ContDiff ℝ n fun r : ℝ ↦ Real.arctan (r / κ) :=
    Real.contDiff_arctan.comp (contDiff_id.div_const κ)
  have h : ContDiff ℝ n fun r : ℝ ↦
      Real.cos (Real.arctan (r / κ)) * g (Real.arctan (r / κ)) :=
    harc.cos.mul (hg.comp harc)
  exact h

/-- The eigenvalue `μ_l = l (l + 1)` is positive for `l ≥ 1`. -/
theorem zonalEigenvalue_pos {l : ℕ} (hl : 1 ≤ l) : 0 < zonalEigenvalue l := by
  have h : (0 : ℝ) < l := Nat.cast_pos.mpr (by omega)
  rw [zonalEigenvalue]
  exact mul_pos h (by linarith)

/-- The frame components of the truncated field of Section 5.6: for every mode `l` of the finite
set `s`, the pair of columns `T l = (B^Y_{·,l}, B^X_{·,l})` gives the radial factors
`Ũ_l^Y = cos β · ∑_{m=1}^{M} B^Y_{m,l} sin ((2m + a_l) β + δ_l)` and
`Ũ_l^X = cos β · ∑_{m=1}^{M+1} B^X_{m,l} sin ((2m + a_l) β + δ_l)` with `β = arctan (r / κ)`,
on the harmonics `Y_{dM l}`, `X_{dM l}`, and `UZ l` is the radial factor of the swirl on
`Z_{dZ l}`. The ansatz (5.20) for the correction is a field of this form. -/
abbrev truncatedProfile (κ : ℝ) (a δ : ℕ → ℝ) (M : ℕ) (s : Finset ℕ) (dM dZ : ℕ → ℕ)
    (T : ℕ → (Fin M → ℝ) × (Fin (M + 1) → ℝ)) (UZ : ℕ → ℝ → ℝ) : ℝ → ℝ → Fin 3 → ℝ :=
  harmonicProfile s dM dZ
    (fun l ↦ physicalRadial κ (radialSeries (a l) (δ l) M (paperSeq (T l).1)))
    (fun l ↦ physicalRadial κ (radialSeries (a l) (δ l) (M + 1) (paperSeq (T l).2))) UZ

/-- **The image of the reconstruction map is the truncated divergence-free subspace, p. 56.**
"Its image is precisely the truncated exactly divergence-free subspace."

Let `κ > 0`, let the modes `l ∈ s` have distinct degrees `dM l ≥ 1` and admissible radial
families, and let the swirl factors be `C¹`. The truncated field with the pairs of columns `T l`
is divergence free at every point off the axis if and only if, for every `l ∈ s`, the pair `T l`
is in the range of the reconstruction map of the mode, with `μ = μ_{dM l}`. So the relations
(5.18) and (5.19) make the field exactly divergence free, and every divergence-free field of
this form arises from them.

The proof is `divergenceFree_iff` at every radius `r = κ tan β`, the compactified form
`physicalRadial_divergence_iff`, and `polarColumn_eq_iff` on the interval `(0, π/2)`. -/
theorem truncatedField_divergenceFree_iff {κ : ℝ} (hκ : 0 < κ) {a δ : ℕ → ℝ} {M : ℕ}
    {s : Finset ℕ} {dM dZ : ℕ → ℕ} (hd : ∀ i ∈ s, ∀ j ∈ s, dM i = dM j → i = j)
    (hdM : ∀ l ∈ s, 1 ≤ dM l) (hfam : ∀ l ∈ s, IsRadialFamily (a l) (δ l))
    (T : ℕ → (Fin M → ℝ) × (Fin (M + 1) → ℝ)) {UZ : ℕ → ℝ → ℝ}
    (hZ : ∀ l ∈ s, ContDiff ℝ 1 (UZ l)) :
    (∀ r : ℝ, 0 < r → ∀ θ ∈ Ioo 0 Real.pi, ∀ φ : ℝ, PDE.divergence
        (axisymmetricField (truncatedProfile κ a δ M s dM dZ T UZ)) (point r θ φ) = 0) ↔
      ∀ l ∈ s, T l ∈
        LinearMap.range (columnReconstruction (a l) (zonalEigenvalue (dM l)) M) := by
  have hY (l : ℕ) (r : ℝ) : ContDiffAt ℝ 1
      (physicalRadial κ (radialSeries (a l) (δ l) M (paperSeq (T l).1))) r :=
    (contDiff_physicalRadial κ
      (contDiff_radialSeries (a l) (δ l) M (paperSeq (T l).1))).contDiffAt
  have hX (l : ℕ) (r : ℝ) : ContDiffAt ℝ 1
      (physicalRadial κ (radialSeries (a l) (δ l) (M + 1) (paperSeq (T l).2))) r :=
    (contDiff_physicalRadial κ
      (contDiff_radialSeries (a l) (δ l) (M + 1) (paperSeq (T l).2))).contDiffAt
  have hYd (l : ℕ) (β : ℝ) :
      DifferentiableAt ℝ (radialSeries (a l) (δ l) M (paperSeq (T l).1)) β :=
    (contDiff_radialSeries (a l) (δ l) M (paperSeq (T l).1) (n := 1)).differentiable
      (by norm_num) β
  -- the divergence-free condition at the radius `r`, mode by mode
  have key (r : ℝ) (hr : 0 < r) :
      (∀ θ ∈ Ioo 0 Real.pi, ∀ φ : ℝ, PDE.divergence
          (axisymmetricField (truncatedProfile κ a δ M s dM dZ T UZ)) (point r θ φ) = 0) ↔
        ∀ l ∈ s,
          r * deriv (physicalRadial κ (radialSeries (a l) (δ l) M (paperSeq (T l).1))) r +
            2 * physicalRadial κ (radialSeries (a l) (δ l) M (paperSeq (T l).1)) r -
            zonalEigenvalue (dM l) *
              physicalRadial κ (radialSeries (a l) (δ l) (M + 1) (paperSeq (T l).2)) r = 0 :=
    divergenceFree_iff (dZ := dZ) hr hd (fun l _ ↦ hY l r) (fun l _ ↦ hX l r)
      fun l hl ↦ (hZ l hl).contDiffAt
  constructor
  · intro h l hl
    rw [mem_range_columnReconstruction_iff]
    refine (polarColumn_eq_iff (hfam l hl) (zonalEigenvalue_pos (hdM l hl)).ne' (T l).1
      (T l).2 Real.pi_div_two_pos).mp fun β hβ ↦ ?_
    have hr : 0 < κ * Real.tan β :=
      mul_pos hκ (Real.tan_pos_of_pos_of_lt_pi_div_two hβ.1 hβ.2)
    have hβ' : β ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [hβ.1, Real.pi_pos], hβ.2⟩
    have h1 := (key (κ * Real.tan β) hr).mp (h (κ * Real.tan β) hr) l hl
    have h2 := (physicalRadial_divergence_iff_at_tan hκ.ne' (zonalEigenvalue (dM l))
      (UX := radialSeries (a l) (δ l) (M + 1) (paperSeq (T l).2)) hβ' (hYd l β)).mp h1
    exact (radialDivergence_sub_eq (radialSeries (a l) (δ l) M (paperSeq (T l).1))
      (radialSeries (a l) (δ l) (M + 1) (paperSeq (T l).2)) (zonalEigenvalue (dM l))
      β).trans h2
  · intro h r hr
    refine (key r hr).mpr fun l hl ↦ ?_
    have hc := (mem_range_columnReconstruction_iff (a l) (zonalEigenvalue (dM l)) (T l)).mp
      (h l hl)
    have hmodal := (polarColumn_eq_iff (hfam l hl) (zonalEigenvalue_pos (hdM l hl)).ne'
      (T l).1 (T l).2 Real.pi_div_two_pos).mpr hc (Real.arctan (r / κ))
      ⟨Real.arctan_pos.mpr (div_pos hr hκ), Real.arctan_lt_pi_div_two (r / κ)⟩
    refine (physicalRadial_divergence_iff κ (zonalEigenvalue (dM l))
      (UX := radialSeries (a l) (δ l) (M + 1) (paperSeq (T l).2)) r
      (hYd l (Real.arctan (r / κ)))).mpr ?_
    exact (radialDivergence_sub_eq (radialSeries (a l) (δ l) M (paperSeq (T l).1))
      (radialSeries (a l) (δ l) (M + 1) (paperSeq (T l).2)) (zonalEigenvalue (dM l))
      (Real.arctan (r / κ))).symm.trans hmodal

/-- **The profile: (5.15), (5.17) and (5.18) together.** Let `κ > 0`, let `s` be a finite set of
modes `l ≥ 1`, and let the swirl factors be `C¹`. The truncated even field
`∑_{l ∈ s} (Ũ_l^Y Y_{2l} + Ũ_l^X X_{2l} + Ũ_l^Z Z_{2l-1})` with the sine expansions (5.17) is
divergence free off the axis if and only if every pair of columns satisfies (5.18) with
`μ_{2l} = 2l (2l + 1)`, that is, lies in the range of the reconstruction map. -/
theorem profile_divergenceFree_iff {κ : ℝ} (hκ : 0 < κ) {M : ℕ} {s : Finset ℕ}
    (hs : ∀ l ∈ s, 1 ≤ l) (T : ℕ → (Fin M → ℝ) × (Fin (M + 1) → ℝ)) {UZ : ℕ → ℝ → ℝ}
    (hZ : ∀ l ∈ s, ContDiff ℝ 1 (UZ l)) :
    (∀ r : ℝ, 0 < r → ∀ θ ∈ Ioo 0 Real.pi, ∀ φ : ℝ, PDE.divergence
        (axisymmetricField (truncatedProfile κ (fun _ ↦ -1) (fun _ ↦ 0) M s (fun l ↦ 2 * l)
          (fun l ↦ 2 * l - 1) T UZ)) (point r θ φ) = 0) ↔
      ∀ l ∈ s, T l ∈ LinearMap.range (columnReconstruction (-1) (zonalEigenvalue (2 * l)) M) :=
  truncatedField_divergenceFree_iff hκ (a := fun _ ↦ -1) (δ := fun _ ↦ 0)
    (dM := fun l ↦ 2 * l) (dZ := fun l ↦ 2 * l - 1) (injOn_two_mul s)
    (fun l hl ↦ by
      have h1 := hs l hl
      change 1 ≤ 2 * l
      omega)
    (fun _ _ ↦ isRadialFamily_neg_one 0) T hZ

/-- The offset of the radial basis of the eigenfunction for the mode `l` of the paper: `-1` for
`l = 1`, where the basis is `cos ((2m - 1) β)`, and `0` for `l ≥ 2`, where it is `sin (2mβ)`
(p. 55). -/
def eigenOffset (l : ℕ) : ℝ :=
  if l = 1 then -1 else 0

/-- The phase of the radial basis of the eigenfunction for the mode `l` of the paper: `π/2`
(cosines) for `l = 1` and `0` (sines) for `l ≥ 2` (p. 55). -/
def eigenPhase (l : ℕ) : ℝ :=
  if l = 1 then Real.pi / 2 else 0

/-- The radial bases of the eigenfunction are admissible families. -/
theorem isRadialFamily_eigen (l : ℕ) : IsRadialFamily (eigenOffset l) (eigenPhase l) := by
  by_cases hl : l = 1
  · rw [eigenOffset, eigenPhase, ite_eq_left hl, ite_eq_left hl]
    exact isRadialFamily_neg_one (Real.pi / 2)
  · rw [eigenOffset, eigenPhase, ite_eq_right hl, ite_eq_right hl]
    exact isRadialFamily_zero_zero

/-- **The eigenfunction: (5.15) and (5.19) together.** Let `κ > 0`, let `s` be a finite set of
modes `l ≥ 1`, and let the swirl factors be `C¹`. The truncated odd field
`∑_{l ∈ s} (ṽ_l^Y Y_{2l-1} + ṽ_l^X X_{2l-1} + ṽ_l^Z Z_{2l})`, with the cosine expansions for
`l = 1` and the expansions in `sin (2mβ)` for `l ≥ 2`, is divergence free off the axis if and
only if every pair of columns satisfies (5.19) with `μ_{2l-1}`, that is, lies in the range of
the reconstruction map. -/
theorem eigenfunction_divergenceFree_iff {κ : ℝ} (hκ : 0 < κ) {M : ℕ} {s : Finset ℕ}
    (hs : ∀ l ∈ s, 1 ≤ l) (T : ℕ → (Fin M → ℝ) × (Fin (M + 1) → ℝ)) {vZ : ℕ → ℝ → ℝ}
    (hZ : ∀ l ∈ s, ContDiff ℝ 1 (vZ l)) :
    (∀ r : ℝ, 0 < r → ∀ θ ∈ Ioo 0 Real.pi, ∀ φ : ℝ, PDE.divergence
        (axisymmetricField (truncatedProfile κ eigenOffset eigenPhase M s (fun l ↦ 2 * l - 1)
          (fun l ↦ 2 * l) T vZ)) (point r θ φ) = 0) ↔
      ∀ l ∈ s, T l ∈ LinearMap.range
        (columnReconstruction (eigenOffset l) (zonalEigenvalue (2 * l - 1)) M) :=
  truncatedField_divergenceFree_iff hκ (a := eigenOffset) (δ := eigenPhase)
    (dM := fun l ↦ 2 * l - 1) (dZ := fun l ↦ 2 * l) (injOn_two_mul_sub_one hs)
    (fun l hl ↦ by
      have h1 := hs l hl
      change 1 ≤ 2 * l - 1
      omega)
    (fun l _ ↦ isRadialFamily_eigen l) T hZ

/-! ### The bridge to the stored coefficients of level 8 -/

/-- The radial evaluator of the profile at level 8 is the series (5.17) of its column: the
entry `m` of the stored column is the coefficient `B_{m+1}` of the paper. -/
theorem oddSineEvaluation_eq_radialSeries {M : ℕ} (c : Fin M → ℝ) (β : ℝ) :
    oddSineEvaluation M β c = radialSeries (-1) 0 M (paperSeq c) β := by
  change ∑ m : Fin M, c m * oddSineMode m β = _
  rw [radialSeries, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have harg : (2 * ((m : ℕ) : ℝ) + 1) * β = (2 * (((m : ℕ) + 1 : ℕ) : ℝ) + -1) * β + 0 := by
    rw [Nat.cast_add, Nat.cast_one]
    ring
  rw [paperSeq_succ_fin, oddSineMode, compactifiedMode, harg]

/-- The positive even eigenvalue of level 8 is `μ_{2(l+1)}`. -/
theorem evenAngularEigenvalue_eq_zonalEigenvalue (l : ℕ) :
    evenAngularEigenvalue l = zonalEigenvalue (2 * (l + 1)) := by
  rw [evenAngularEigenvalue, zonalEigenvalue, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
    Nat.cast_one]
  ring

/-- **The polar coefficients of level 8 are minus the `B^{U,X}` of (5.18).** For every stored
radial column `c` and every column index `l`, `polarCoefficients c l` of level 8 is minus the
polar column that (5.18) assigns to `c`, with `μ = evenAngularEigenvalue l = μ_{2(l+1)}`. The
sign is the sign of the polar basis: level 8 and the authors' code evaluate the polar
coefficients against `-S'`, the paper against `X_l = +S' e_θ`
(`polarAngularBasis_eq_neg_zonalHarmonicDeriv`).

The proof does not compare the stencils. Level 8 proves that its coefficients satisfy the
compactified constraint (`modal_divergence_eq_zero`), and by `polarColumn_eq_iff` the constraint
has only one solution. -/
theorem polarCoefficients_eq_neg_polarColumn {M : ℕ} (c : Fin M → ℝ) (l : ℕ) :
    polarCoefficients c l = -polarColumn (-1) (evenAngularEigenvalue l) M c := by
  have hμ : evenAngularEigenvalue l ≠ 0 := by
    unfold evenAngularEigenvalue
    positivity
  have hfun : radialSeries (-1) 0 M (paperSeq c) = fun t ↦ oddSineEvaluation M t c :=
    funext fun t ↦ (oddSineEvaluation_eq_radialSeries c t).symm
  have h : -polarCoefficients c l = polarColumn (-1) (evenAngularEigenvalue l) M c := by
    refine (polarColumn_eq_iff (isRadialFamily_neg_one 0) hμ c (-polarCoefficients c l)
      zero_lt_one).mp fun β _ ↦ ?_
    rw [hfun, ← oddSineEvaluation_eq_radialSeries (-polarCoefficients c l) β, map_neg]
    linear_combination modal_divergence_eq_zero c l β
  rw [← h, neg_neg]

/-- **The stored candidate of level 8 is in the range of the reconstruction map.** For every
candidate and every column `l`, the pair of the stored radial column and of the polar column in
the sign of the paper is in the range of the reconstruction map of the mode `Y_{2(l+1)}`. With
`CandidateCoefficients.divergence_cartesianVelocity` of level 8 this is the statement that the
candidate is one of the divergence-free fields of `profile_divergenceFree_iff`. -/
theorem candidate_mem_range_columnReconstruction {M L : ℕ} (B : CandidateCoefficients M L)
    (l : Fin L) :
    ((fun m ↦ B.radial m l), -polarCoefficients (fun m ↦ B.radial m l) l) ∈
      LinearMap.range (columnReconstruction (-1) (zonalEigenvalue (2 * (l.val + 1))) M) := by
  refine (mem_range_columnReconstruction_iff _ _ _).mpr ?_
  change -polarCoefficients (fun m ↦ B.radial m l) l =
    polarColumn (-1) (zonalEigenvalue (2 * (l.val + 1))) M fun m ↦ B.radial m l
  rw [← evenAngularEigenvalue_eq_zonalEigenvalue, polarCoefficients_eq_neg_polarColumn, neg_neg]

/-- The radial basis of the eigenfunction at level 8, column `l` counted from zero, is the
family of the mode `l + 1` of the paper: cosines for the first column, `sin (2mβ)` for the
others. -/
theorem radialMode_eq_compactifiedMode (l m : ℕ) (β : ℝ) :
    Eigenpair.radialMode l m β =
      compactifiedMode (eigenOffset (l + 1)) (eigenPhase (l + 1)) (m + 1) β := by
  by_cases hl : l = 0
  · have hl1 : l + 1 = 1 := by omega
    rw [Eigenpair.radialMode, eigenOffset, eigenPhase, ite_eq_left hl, ite_eq_left hl1,
      ite_eq_left hl1, Eigenpair.oddCosineMode, compactifiedMode, Real.sin_add_pi_div_two,
      Nat.cast_add, Nat.cast_one]
    congr 1
    ring
  · have hl1 : ¬l + 1 = 1 := by omega
    rw [Eigenpair.radialMode, eigenOffset, eigenPhase, ite_eq_right hl, ite_eq_right hl1,
      ite_eq_right hl1, Eigenpair.evenSineMode, compactifiedMode, Nat.cast_add, Nat.cast_one]
    congr 1
    ring

/-- The radial evaluator of the eigenfunction at level 8 is the series of its column in the
family of the mode `l + 1` of the paper. -/
theorem radialEvaluation_eq_radialSeries {M : ℕ} (l : ℕ) (c : Fin M → ℝ) (β : ℝ) :
    Eigenpair.radialEvaluation M l β c =
      radialSeries (eigenOffset (l + 1)) (eigenPhase (l + 1)) M (paperSeq c) β := by
  change ∑ m : Fin M, c m * Eigenpair.radialMode l m β = _
  rw [radialSeries, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [paperSeq_succ_fin, radialMode_eq_compactifiedMode]

/-- The odd eigenvalue of level 8 is `μ_{2l+1}`, the `μ_{2l-1}` of the paper for the mode
`l + 1`. -/
theorem angularEigenvalue_eq_zonalEigenvalue {L : ℕ} (l : Fin L) :
    Eigenpair.angularEigenvalue l = zonalEigenvalue (2 * l.val + 1) := by
  rw [Eigenpair.angularEigenvalue, zonalEigenvalue, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one]
  ring

/-- **The polar coefficients of the eigenfunction at level 8 are minus the `B^{v,X}` of
(5.19).** For every stored radial column `c` and every column `l` (counted from zero, the mode
`l + 1` of the paper), `Eigenpair.polarCoefficients c l` is minus the polar column that (5.19)
assigns to `c`: the first line for the first column, the second line for the others. The proof
is the uniqueness of the solution of the compactified constraint, as for the profile. -/
theorem eigenPolarCoefficients_eq_neg_polarColumn {M L : ℕ} (c : Fin M → ℝ) (l : Fin L) :
    Eigenpair.polarCoefficients c l =
      -polarColumn (eigenOffset (l.val + 1)) (Eigenpair.angularEigenvalue l) M c := by
  have hμ : Eigenpair.angularEigenvalue l ≠ 0 := by
    unfold Eigenpair.angularEigenvalue
    positivity
  have hfun : radialSeries (eigenOffset (l.val + 1)) (eigenPhase (l.val + 1)) M (paperSeq c) =
      fun t ↦ Eigenpair.radialEvaluation M l t c :=
    funext fun t ↦ (radialEvaluation_eq_radialSeries l c t).symm
  have h : -Eigenpair.polarCoefficients c l =
      polarColumn (eigenOffset (l.val + 1)) (Eigenpair.angularEigenvalue l) M c := by
    refine (polarColumn_eq_iff (isRadialFamily_eigen (l.val + 1)) hμ c
      (-Eigenpair.polarCoefficients c l) zero_lt_one).mp fun β _ ↦ ?_
    rw [hfun, ← radialEvaluation_eq_radialSeries l (-Eigenpair.polarCoefficients c l) β,
      map_neg]
    linear_combination Eigenpair.modal_divergence_eq_zero c l β
  rw [← h, neg_neg]

/-! ### The remark after (5.17): the behaviour at `β = π/2` -/

/-- `sin ((2m + 1) π/2) = (-1)^m`. -/
theorem sin_odd_mul_pi_div_two (m : ℕ) :
    Real.sin ((2 * (m : ℝ) + 1) * (Real.pi / 2)) = (-1) ^ m := by
  rw [show (2 * (m : ℝ) + 1) * (Real.pi / 2) = (m : ℝ) * Real.pi + Real.pi / 2 by ring,
    Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]

/-- **The remark after (5.17), p. 55.**
"`sin ((2m - 1) β) = (-1)^(m-1) + O((π/2 - β)²)`."

For every `m` (the mode `m + 1` of the paper) and every `β`,
`|sin ((2m + 1) β) - (-1)^m| ≤ (2m + 1)² / 2 · (π/2 - β)²`. The proof writes
`sin ((2m + 1) β) = (-1)^m cos ((2m + 1) (π/2 - β))` and uses `1 - x²/2 ≤ cos x ≤ 1`. -/
theorem abs_sin_odd_sub_neg_one_pow_le (m : ℕ) (β : ℝ) :
    |Real.sin ((2 * (m : ℝ) + 1) * β) - (-1) ^ m| ≤
      (2 * (m : ℝ) + 1) ^ 2 / 2 * (Real.pi / 2 - β) ^ 2 := by
  have hcos : Real.cos ((2 * (m : ℝ) + 1) * (Real.pi / 2)) = 0 := by
    rw [show (2 * (m : ℝ) + 1) * (Real.pi / 2) = (m : ℝ) * Real.pi + Real.pi / 2 by ring,
      Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]
  have hmode : Real.sin ((2 * (m : ℝ) + 1) * β) =
      (-1) ^ m * Real.cos ((2 * (m : ℝ) + 1) * (Real.pi / 2 - β)) := by
    rw [show (2 * (m : ℝ) + 1) * β =
        (2 * (m : ℝ) + 1) * (Real.pi / 2) - (2 * (m : ℝ) + 1) * (Real.pi / 2 - β) by ring,
      Real.sin_sub, sin_odd_mul_pi_div_two, hcos, zero_mul, sub_zero]
  have h1 := Real.one_sub_sq_div_two_le_cos (x := (2 * (m : ℝ) + 1) * (Real.pi / 2 - β))
  have h2 := Real.cos_le_one ((2 * (m : ℝ) + 1) * (Real.pi / 2 - β))
  rw [hmode, show (-1 : ℝ) ^ m * Real.cos ((2 * (m : ℝ) + 1) * (Real.pi / 2 - β)) - (-1) ^ m =
      (-1) ^ m * (Real.cos ((2 * (m : ℝ) + 1) * (Real.pi / 2 - β)) - 1) by ring,
    abs_mul, abs_neg_one_pow, one_mul, abs_of_nonpos (by linarith)]
  calc -(Real.cos ((2 * (m : ℝ) + 1) * (Real.pi / 2 - β)) - 1)
      ≤ ((2 * (m : ℝ) + 1) * (Real.pi / 2 - β)) ^ 2 / 2 := by linarith
    _ = (2 * (m : ℝ) + 1) ^ 2 / 2 * (Real.pi / 2 - β) ^ 2 := by ring

/-- **The far-field form of a truncated radial factor, p. 55.** "`Û = Ũ / cos β = A (θ) +
O((π/2 - β)²)`."

For every stored column `c` and every `β`, the series (5.17) differs from its value at
`β = π/2` by at most `(∑ₘ |c m| (2m + 1)² / 2) · (π/2 - β)²`. The value at `π/2` is the
coefficient `farFieldCoefficient` of level 8 divided by the scale; the statement for the field
is `hasSymbolDecay_cartesianVelocity_sub_farField` of level 8. -/
theorem abs_oddSineEvaluation_sub_le {M : ℕ} (c : Fin M → ℝ) (β : ℝ) :
    |oddSineEvaluation M β c - oddSineEvaluation M (Real.pi / 2) c| ≤
      (∑ m : Fin M, |c m| * ((2 * ((m : ℕ) : ℝ) + 1) ^ 2 / 2)) * (Real.pi / 2 - β) ^ 2 := by
  have hval (m : Fin M) : oddSineMode m (Real.pi / 2) = (-1) ^ (m : ℕ) := by
    rw [oddSineMode]
    exact sin_odd_mul_pi_div_two m
  have hdiff : oddSineEvaluation M β c - oddSineEvaluation M (Real.pi / 2) c =
      ∑ m : Fin M, c m * (Real.sin ((2 * ((m : ℕ) : ℝ) + 1) * β) - (-1) ^ (m : ℕ)) := by
    change (∑ m : Fin M, c m * oddSineMode m β) -
      (∑ m : Fin M, c m * oddSineMode m (Real.pi / 2)) = _
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hval, oddSineMode]
    ring
  rw [hdiff, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_sin_odd_sub_neg_one_pow_le m β) (abs_nonneg _)

/-! ### (5.21): the linearization of the residual, as an exact identity -/

/-- **(5.21), p. 56, as an exact identity.** "Motivated by Newton's method, we linearize
`R^U_sph` around `(Ū, P̄)`, yielding the following equation:
`-½ δU - ½ r ∂_r δU + Ū · ∇δU + δU · ∇Ū + ∇δP - ΔδU = -R^U_sph (Ū, P̄)`", with
"`R^U_sph (Ū, P̄) = -½ Ū - ½ r ∂_r Ū + Ū · ∇Ū + ∇P̄ - ΔŪ`".

For all fields `Ū`, `δU` that are `C²` at `x` and all pressures `P̄`, `δP` differentiable at
`x`, in every dimension: the residual at `(Ū + δU, P̄ + δP)` is the residual at `(Ū, P̄)` plus
the left side of (5.21) plus `δU · ∇δU`. So (5.21) is the equation "new residual `= 0`" with the
quadratic term `δU · ∇δU` dropped, and a solution of (5.21) leaves exactly this term as the new
residual. The residual is the Cartesian one, `stationaryVelocityOperator Ū + ∇P̄`;
`frameCoords_eq_momentumSph` identifies it with `R^U_sph`.

The proof is `NavierStokes.stationaryVelocityOperator_add_smul` at `t = 1` and the additivity of
the gradient. -/
theorem residual_add {n : ℕ} {U δU : ℝ^n → ℝ^n} {P δP : ℝ^n → ℝ} {x : ℝ^n}
    (hU : ContDiffAt ℝ 2 U x) (hδU : ContDiffAt ℝ 2 δU x) (hP : DifferentiableAt ℝ P x)
    (hδP : DifferentiableAt ℝ δP x) :
    stationaryVelocityOperator (U + δU) x + gradient (P + δP) x =
      (stationaryVelocityOperator U x + gradient P x) +
        (stationaryVelocityLinearization U δU x + gradient δP x) +
        PDE.advectiveDerivative δU δU x := by
  have h := stationaryVelocityOperator_add_smul hU hδU 1
  have hfun : (fun y ↦ U y + (1 : ℝ) • δU y) = U + δU := funext fun y ↦ by simp
  rw [hfun, one_smul, one_pow, one_smul] at h
  rw [h, PDE.gradient_add_of_differentiableAt P δP x hP hδP]
  abel

/-- **(5.21) in spherical components.** For velocities with components `Ū`, `δU` that are `C²`
and pressures `P̄`, `δP` that are `C¹` at `(r, θ)`, with `r > 0` and `0 < θ < π`: the frame
components of the residual of the sum of the two fields are
`R^U_sph (Ū, P̄)` (`momentumSph`), plus the left side of (5.21) (`eigenMomentumSph Ū δU δP`),
plus `δU · ∇_sph δU`. -/
theorem frameCoords_residual_add {U δU : ℝ → ℝ → Fin 3 → ℝ} {P δP : ℝ → ℝ → ℝ} {r θ : ℝ}
    (hr : 0 < r) (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) (hU : ContDiffAt ℝ 2 (Function.uncurry U) (r, θ))
    (hδU : ContDiffAt ℝ 2 (Function.uncurry δU) (r, θ))
    (hP : ContDiffAt ℝ 1 (Function.uncurry P) (r, θ))
    (hδP : ContDiffAt ℝ 1 (Function.uncurry δP) (r, θ)) :
    frameCoords (point r θ φ)
        (stationaryVelocityOperator (axisymmetricField U + axisymmetricField δU)
            (point r θ φ) +
          gradient (axisymmetricFunction P + axisymmetricFunction δP) (point r θ φ)) =
      momentumSph U P r θ + eigenMomentumSph U δU δP r θ + δU r θ ᵥ* gradientSph δU r θ := by
  have hUc := contDiffAt_axisymmetricField_point hr hθ φ hU
  have hδUc := contDiffAt_axisymmetricField_point hr hθ φ hδU
  have hPc := (contDiffAt_axisymmetricFunction_point hr hθ φ hP).differentiableAt (by norm_num)
  have hδPc :=
    (contDiffAt_axisymmetricFunction_point hr hθ φ hδP).differentiableAt (by norm_num)
  rw [residual_add hUc hδUc hPc hδPc, frameCoords_add, frameCoords_add,
    frameCoords_eq_momentumSph (φ := φ) hr hθ hU hP,
    eigenvalue_problem (φ := φ) hr hθ (hU.of_le (by norm_num)) hδU hδP,
    advectiveDerivative_eq_vecMul_gradientSph (φ := φ) (A := δU) hr hθ
      (hδU.of_le (by norm_num))]

/-! ### The eigenvalue from the orthogonality of the residual -/

/-- **The eigenvalue is determined by the orthogonality of the residual.** "Notice that by
Assumption 1, the residue is orthogonal to `v̄` and `λ̄` is uniquely determined given `v̄`"
(p. 57); "the orthogonality condition `⟨E_v, v̄⟩ = 0` is satisfied upon a possible modification
of `λ̄`" (Assumption 1, p. 6).

In every real inner product space, for `v ≠ 0`, every `w` and every real `λ`: the residual
`w - λ v` is orthogonal to `v` if and only if `λ = ⟪w, v⟫ / ⟪v, v⟫`. For the eigenvalue equation
`w = L(Ū) v̄ + ∇q̄` and the residual is `E_v`. The paper does not print the quotient. -/
theorem eigenvalue_eq_quotient_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w v : E} (hv : v ≠ 0) (lam : ℝ) :
    ⟪w - lam • v, v⟫ = 0 ↔ lam = ⟪w, v⟫ / ⟪v, v⟫ := by
  have hvv : ⟪v, v⟫ ≠ 0 := fun h ↦ hv (inner_self_eq_zero.mp h)
  rw [inner_sub_left, real_inner_smul_left, sub_eq_zero, eq_div_iff hvv]
  exact eq_comm

/-- **The update of the eigenvalue.** In every real inner product space, for `v ≠ 0`, every `w`
and every starting value `λ₀`: the eigenvalue that makes the residual orthogonal to `v` is
`λ₀ + ⟪w - λ₀ v, v⟫ / ⟪v, v⟫`, the old value plus the component of the old residual along `v`.
This is the form in which the authors' code updates `λ` after `v` and `q`
("we thus update `v̄` and `q̄` before updating `λ̄`", p. 57). -/
theorem eigenvalue_update {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {w v : E}
    (hv : v ≠ 0) (lam₀ : ℝ) :
    ⟪w, v⟫ / ⟪v, v⟫ = lam₀ + ⟪w - lam₀ • v, v⟫ / ⟪v, v⟫ := by
  have hvv : ⟪v, v⟫ ≠ 0 := fun h ↦ hv (inner_self_eq_zero.mp h)
  have hself : ⟪v, v⟫ / ⟪v, v⟫ = 1 := div_self hvv
  rw [inner_sub_left, real_inner_smul_left]
  linear_combination lam₀ * hself

/-- **The eigenvalue of the approximate eigenpair, as a quotient of integrals.** Let `Ū`, `v̄`
be fields on `ℝ³` and `q̄` a pressure such that `(L(Ū) v̄ + ∇q̄) · v̄` and `|v̄|²` are integrable
and `∫ |v̄|² ≠ 0`. The residual `E_v = L(Ū) v̄ - λ v̄ + ∇q̄` of the second equation of (1.12)
(p. 6) satisfies `∫ E_v · v̄ = 0` if and only if
`λ = ∫ (L(Ū) v̄ + ∇q̄) · v̄ / ∫ |v̄|²`. Here `L(Ū) v̄ - λ v̄` is `linearizedVelocityResidual`
of level 8. -/
theorem integral_residual_inner_eq_zero_iff {U v : ℝ^3 → ℝ^3} {q : ℝ^3 → ℝ} (lam : ℝ)
    (hLv : Integrable fun x ↦ ⟪stationaryVelocityLinearization U v x + gradient q x, v x⟫)
    (hvv : Integrable fun x ↦ ⟪v x, v x⟫) (hv : ∫ x, ⟪v x, v x⟫ ≠ 0) :
    ∫ x, ⟪linearizedVelocityResidual U v lam x + gradient q x, v x⟫ = 0 ↔
      lam = (∫ x, ⟪stationaryVelocityLinearization U v x + gradient q x, v x⟫) /
        ∫ x, ⟪v x, v x⟫ := by
  have hpt : (fun x ↦ ⟪linearizedVelocityResidual U v lam x + gradient q x, v x⟫) =
      fun x ↦ ⟪stationaryVelocityLinearization U v x + gradient q x, v x⟫ -
        lam * ⟪v x, v x⟫ := by
    funext x
    rw [linearizedVelocityResidual, sub_add_eq_add_sub, inner_sub_left, real_inner_smul_left]
  rw [hpt, integral_sub hLv (hvv.const_mul lam), integral_const_mul, sub_eq_zero,
    eq_div_iff hv]
  exact eq_comm

/-! ### The stored candidates are in the parity classes of Section 5.2 -/

/-- Every stored profile of level 8 is even in `z` in the sense of Section 5.2 (p. 49). This is
`CandidateCoefficients.cartesianVelocity_equatorialReflection`. -/
theorem isEvenInZ_cartesianVelocity {M L : ℕ} (B : CandidateCoefficients M L) :
    IsEvenInZ B.cartesianVelocity :=
  isEvenInZ_iff.mpr B.cartesianVelocity_equatorialReflection

/-- Every stored field of the odd sector of level 8 is odd in `z` in the sense of Section 5.2
(p. 50). This is `OddCoefficients.cartesianVelocity_equatorialReflection`. -/
theorem isOddInZ_cartesianVelocity {M L : ℕ}
    (B : NavierStokes.Nonuniqueness.FiniteRank.OddCoefficients M L) :
    IsOddInZ B.cartesianVelocity :=
  isOddInZ_iff.mpr B.cartesianVelocity_equatorialReflection

end NavierStokes.Nonuniqueness.Exact.Construction
