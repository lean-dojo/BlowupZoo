/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import Elliptic.DeGiorgi.Family
import Questions.Elliptic

/-!
# The example of Giusti and Miranda: coefficients analytic in the solution

## Motivation

De Giorgi's coefficients are discontinuous functions of the point. Can a weak solution of an
elliptic system be discontinuous when the coefficients are analytic functions of the solution,
as in the Euler equations of a regular integral `∫ a(v)(∇v, ∇v)` (the question
`"systems-analytic"`)? Giusti and Miranda answered yes in 1968.

## The idea

Their coefficients are `a(v)(ξ, η) = ξ : η + (B(v) : ξ)(B(v) : η)` with
`B(v) = I + (4 / (n - 2)) v ⊗ v / (1 + |v|²)`, a rational function of `v` without poles, and their
map is `u(x) = x / |x|`. On this map `|u| = 1`, so `B(u(x)) = I + (2 / (n - 2)) x ⊗ x / |x|²`: the
coefficients `a(u(x))` along the map are those of the family of `Elliptic.DeGiorgi.Family` with
`a = 1` and `c = 2 / (n - 2)`. For these numbers and `γ = 1` one has `κ = n - 1` and `μ = 1`, and
the characteristic equation `γ (γ - n) + κ μ = 0` holds. So `∫ a(u)(∇u, ∇φ) = 0`, and `x / |x|` is
in `W^{1,2}` because `2 < n`.

The Euler equations of the integral have one more term, the derivative of `a(v)(∇u, ∇u)` in `v`.
Since `a(v)(ξ, ξ) = |ξ|² + (B(v) : ξ)²` and `B(v) : ξ = tr ξ + (4 / (n - 2)) ⟨v, ξ v⟩ / (1 + |v|²)`,
this term vanishes at `v = u(x)`, `ξ = ∇u(x)`: the gradient is a symmetric matrix and
`∇u(x) u(x) = 0`, so `⟨v, ξ v⟩` and its derivative in `v` are zero there.

The map is bounded and takes opposite values of norm one at `x` and `-x`, so no function that
agrees with it almost everywhere near the origin is continuous at the origin.

## Main results

* `Elliptic.GiustiMiranda.contDiff_coeff` (all `n`, all matrices): every coefficient
  `v ↦ a(v)(ξ, η)` is an analytic function of `v`.
* `Elliptic.GiustiMiranda.legendre_comp` (all `n ≥ 3`, all measurable maps `w`): the coefficients
  `a(w(x))` are elliptic with constant `1` and bounded by `1 + n + 8 / (n - 2) + 16 / (n - 2)²`,
  a bound that does not depend on `w`.
* `Elliptic.GiustiMiranda.coeff_radial` (all `n`): along `x / |x|` the coefficients are
  `Elliptic.coeff 1 (2 / (n - 2))`.
* `Elliptic.GiustiMiranda.isWeakSolution` (one example in each dimension `n ≥ 3`, on every bounded
  open set): `x / |x|` is in `W^{1,2}` and is a weak solution of the system with the coefficients
  `a(u(x))`.
* `Elliptic.GiustiMiranda.isMinimizer` (one example in each dimension `n ≥ 3`, on every bounded
  open set): with the coefficients frozen along the map, `x / |x|` minimizes the quadratic energy
  `∫ a(u(x))(∇v, ∇v)`. This is not minimality for the integral `∫ a(v)(∇v, ∇v)`.
* `Elliptic.GiustiMiranda.euler_lagrange` (one example in each dimension `n ≥ 3`, on every
  bounded open set): `x / |x|` satisfies the Euler equations of the integral in weak form.
* `Elliptic.GiustiMiranda.counterexample` (one example in each dimension `n ≥ 3`): all of it on
  the unit ball, with no representative of `x / |x|` continuous at the origin.

## Relations

`isWeakSolution` and `isMinimizer` are the members `a = 1`, `c = 2 / (n - 2)`, `γ = 1` of
`Elliptic.isWeakSolution_radial` and `Elliptic.isMinimizer_radial`, as
`Elliptic.DeGiorgi.isWeakSolution` and `Elliptic.DeGiorgi.isMinimizer` are the members
`a = n - 2`, `c = n`. `legendre_comp` is a case of `Elliptic.legendre_of_weight`. The
singularity is of another kind: De Giorgi's map is unbounded (`Elliptic.unboundedNear_radial`,
`γ > 1`), this one is bounded and discontinuous (`Elliptic.not_continuousAt_radial_one`,
`γ = 1`). In Podio Guidugli's conditions for the family this is the boundary case `α + 1 = 0`.
That the example of Giusti and Miranda is this member is in the Appendix of his paper (Remark 1,
pp. 418–419): with his numbers `b = 2 / (n - 2)`, `c = 1`, so that `α = -1`, and the matrix
`x ⊗ x / |x|²` replaced by `2 u ⊗ u / (1 + |u|²)`.

## What stays open

Giusti and Miranda's paper could not be opened. The integrand is the one that the review of the
paper in zbMATH prints, a square `(B(v) : ∇v)²`, and the review says that the system of the paper
is that of the Euler equations of the integral. Mingione's survey (2006, formula (3.3)) prints
the same two brackets `B` contracted with the gradient in the other order of the indices, which
is another integrand; the review's is used here, and it is the one of Podio Guidugli's Appendix.
The survey states that `x / |x|` minimizes the integral that it prints locally for large `n`.
Minimality for the integral `∫ a(v)(∇v, ∇v)` of Giusti and Miranda is not proved here; with the
coefficients frozen along the map, `x / |x|` minimizes the quadratic energy `∫ a(u(x))(∇v, ∇v)`
(`isMinimizer`). The Euler equations are stated in weak form against smooth maps with compact
support; that the integral is differentiable along such variations of `x / |x|` is not proved.
-/

open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace

namespace Elliptic.GiustiMiranda

variable {n : ℕ}

/-- The matrix `B(v) = I + (4 / (n - 2)) v ⊗ v / (1 + |v|²)` of Giusti and Miranda, a function of
the value `v` of the map. -/
noncomputable def weight (n : ℕ) (v : ℝ^n) : ℝ^n →L[ℝ] ℝ^n :=
  ContinuousLinearMap.id ℝ (ℝ^n) + (4 / ((n : ℝ) - 2) / (1 + ‖v‖ ^ 2)) • outer v

/-- The coefficients `a(v)(ξ, η) = ξ : η + (B(v) : ξ)(B(v) : η)` of Giusti and Miranda: those of
the integral `∫ |∇u|² + (B(u) : ∇u)²`. -/
noncomputable def coeff (n : ℕ) (v : ℝ^n) (ξ η : ℝ^n →L[ℝ] ℝ^n) : ℝ :=
  frob ξ η + frob (weight n v) ξ * frob (weight n v) η

/-! ## The coefficients as functions of the value -/

/-- `B(v) : ξ = tr ξ + (4 / (n - 2)) ⟨v, ξ v⟩ / (1 + |v|²)`. -/
theorem frob_weight_left (n : ℕ) (v : ℝ^n) (ξ : ℝ^n →L[ℝ] ℝ^n) :
    frob (weight n v) ξ = frob (ContinuousLinearMap.id ℝ (ℝ^n)) ξ +
      4 / ((n : ℝ) - 2) / (1 + ‖v‖ ^ 2) * ⟪v, ξ v⟫_ℝ := by
  rw [weight, frob_add_left, frob_smul_left, frob_outer_left]

/-- The pairing `B(v) : ξ` is an analytic function of `v`: a quadratic form in `v` divided by
`1 + |v|²`, which does not vanish. -/
theorem contDiff_frob_weight (n : ℕ) (ξ : ℝ^n →L[ℝ] ℝ^n) :
    ContDiff ℝ ω fun v : ℝ^n ↦ frob (weight n v) ξ := by
  have h1 : ContDiff ℝ ω fun v : ℝ^n ↦ 1 + ‖v‖ ^ 2 := contDiff_const.add (contDiff_norm_sq ℝ)
  have h2 : ContDiff ℝ ω fun v : ℝ^n ↦ ⟪v, ξ v⟫_ℝ := contDiff_id.inner ℝ ξ.contDiff
  simp only [frob_weight_left]
  exact contDiff_const.add ((contDiff_const.div h1 fun v ↦ by positivity).mul h2)

/-- **The coefficients of Giusti and Miranda are analytic in the solution.** For all matrices `ξ`
and `η` the coefficient `v ↦ a(v)(ξ, η)` is an analytic function on `ℝⁿ`. -/
theorem contDiff_coeff (n : ℕ) (ξ η : ℝ^n →L[ℝ] ℝ^n) :
    ContDiff ℝ ω fun v : ℝ^n ↦ coeff n v ξ η := by
  simp only [coeff]
  exact contDiff_const.add ((contDiff_frob_weight n ξ).mul (contDiff_frob_weight n η))

/-- `|B(v)|² ≤ n + 8 / (n - 2) + 16 / (n - 2)²` for every value `v`, in every dimension `n ≥ 3`.
With `s = (4 / (n - 2)) |v|² / (1 + |v|²)`, which lies between `0` and `4 / (n - 2)`,
`|B(v)|² = n + 2 s + s²`. -/
theorem frob_weight_self_le (hn : 3 ≤ n) (v : ℝ^n) :
    frob (weight n v) (weight n v) ≤ (n : ℝ) + 8 / ((n : ℝ) - 2) + 16 / ((n : ℝ) - 2) ^ 2 := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < (n : ℝ) - 2 := by linarith
  -- the number `s` lies between `0` and `4 / (n - 2)`
  have hs0 : 0 ≤ 4 / ((n : ℝ) - 2) / (1 + ‖v‖ ^ 2) * ‖v‖ ^ 2 := by positivity
  have hs1 : 4 / ((n : ℝ) - 2) / (1 + ‖v‖ ^ 2) * ‖v‖ ^ 2 ≤ 4 / ((n : ℝ) - 2) := by
    have hc : 0 ≤ 4 / ((n : ℝ) - 2) := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_add, mul_one]
    linarith
  calc frob (weight n v) (weight n v)
      = (n : ℝ) + 2 * (4 / ((n : ℝ) - 2) / (1 + ‖v‖ ^ 2) * ‖v‖ ^ 2) +
          (4 / ((n : ℝ) - 2) / (1 + ‖v‖ ^ 2) * ‖v‖ ^ 2) ^ 2 := by
        simp only [weight, frob_add_left, frob_add_right, frob_smul_left, frob_smul_right,
          frob_id_id, frob_id_outer, frob_outer_id, frob_outer_outer]
        ring
    _ ≤ (n : ℝ) + 2 * (4 / ((n : ℝ) - 2)) + (4 / ((n : ℝ) - 2)) ^ 2 := by gcongr
    _ = (n : ℝ) + 8 / ((n : ℝ) - 2) + 16 / ((n : ℝ) - 2) ^ 2 := by
        rw [div_pow]
        ring

/-- **The coefficients are elliptic for every value of the map, with one bound.** For `n ≥ 3` and
every measurable map `w`, the coefficients `a(w(x))` are bilinear, measurable, elliptic with
constant `1` and bounded by `1 + n + 8 / (n - 2) + 16 / (n - 2)²`, which does not depend on `w`.
It is the case `b(x) = B(w(x))` of `Elliptic.legendre_of_weight`. -/
theorem legendre_comp (hn : 3 ≤ n) {w : ℝ^n → ℝ^n} (hw : Measurable w) :
    Legendre (fun x : ℝ^n ↦ coeff n (w x)) 1
      (1 + ((n : ℝ) + 8 / ((n : ℝ) - 2) + 16 / ((n : ℝ) - 2) ^ 2)) :=
  legendre_of_weight (b := fun x ↦ weight n (w x))
    (fun ξ ↦ (contDiff_frob_weight n ξ).continuous.measurable.comp hw)
    (fun x ↦ frob_weight_self_le hn (w x))

/-! ## The map `x / |x|` -/

/-- Along `u(x) = x / |x|` the matrix `B(u(x))` is `I + (2 / (n - 2)) x ⊗ x / |x|²`, because
`|u| = 1`. -/
theorem weight_radial (n : ℕ) (x : ℝ^n) :
    weight n (radial 1 x) = Elliptic.weight 1 (2 / ((n : ℝ) - 2)) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · ext1 h
    simp [weight, Elliptic.weight, radial]
  · have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    rw [weight, Elliptic.weight, norm_radial_one hx, radial, outer_smul, one_smul, smul_smul]
    congr 2
    rw [Real.rpow_neg (norm_nonneg x), Real.rpow_one]
    field_simp
    ring

/-- Along `u(x) = x / |x|` the coefficients of Giusti and Miranda are those of the family with
`a = 1`, `c = 2 / (n - 2)`. -/
theorem coeff_radial (n : ℕ) (x : ℝ^n) :
    coeff n (radial 1 x) = Elliptic.coeff 1 (2 / ((n : ℝ) - 2)) x := by
  funext ξ η
  rw [coeff, Elliptic.coeff, weight_radial]

/-- The numbers `a = 1`, `c = 2 / (n - 2)`, `γ = 1` satisfy the characteristic equation of the
family, for `n ≥ 3`: `κ = n - 1` and `μ = 1`. -/
theorem char_eq (hn : 3 ≤ n) :
    (1 : ℝ) * (1 - n) + (1 * n + 2 / ((n : ℝ) - 2) - (1 + 2 / ((n : ℝ) - 2)) * 1) *
      (2 / ((n : ℝ) - 2) * (n - 1) - (1 + 2 / ((n : ℝ) - 2)) * 1) = 0 := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h : (n : ℝ) - 2 ≠ 0 := by linarith
  field_simp
  ring

/-- **The map `x / |x|` solves the system with the coefficients `a(u)`.** For `n ≥ 3` and every
bounded open set `Ω` of `ℝⁿ`, `u(x) = x / |x|` is in `W^{1,2}` and `∫_Ω a(u)(∇u, ∇φ) = 0` for
every smooth `φ` with compact support in `Ω`. It is the member `a = 1`, `c = 2 / (n - 2)`,
`γ = 1` of `Elliptic.isWeakSolution_radial`. -/
@[answers "systems-family" : example]
theorem isWeakSolution (hn : 3 ≤ n) {Ω : Set (ℝ^n)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) :
    IsWeakSolution Ω (fun x ↦ coeff n (radial 1 x)) (radial 1) (radialGrad 1) := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [funext (coeff_radial n)]
  exact isWeakSolution_radial (by omega) one_ne_zero (by linarith) (char_eq hn) hΩ hb

/-- **With the coefficients frozen along the map, `x / |x|` minimizes the quadratic energy.** For
`n ≥ 3` and every bounded open set `Ω`, `u(x) = x / |x|` minimizes `∫ a(u(x))(∇v, ∇v)` on `Ω` and
on every open subset `U`, among the maps `v = u + ψ` with `ψ ∈ W₀^{1,2}(U)`. The coefficients are
those at `u(x)` for every competitor `v`, so this is not minimality for the integral
`∫ a(v)(∇v, ∇v)` of Giusti and Miranda. It is the member `a = 1`, `c = 2 / (n - 2)`, `γ = 1` of
`Elliptic.isMinimizer_radial`. -/
@[answers "systems-family" : example]
theorem isMinimizer (hn : 3 ≤ n) {Ω : Set (ℝ^n)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) :
    IsMinimizer Ω (fun x ↦ coeff n (radial 1 x)) (radialGrad 1) := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [funext (coeff_radial n)]
  exact isMinimizer_radial (by omega) one_ne_zero (by linarith) (char_eq hn) hΩ hb

/-! ## The Euler equations of the integral -/

/-- For a self-adjoint matrix `ξ` and a value `v₀` with `ξ v₀ = 0`, the function
`v ↦ a(v)(ξ, ξ)` has derivative zero at `v₀`. Indeed `a(v)(ξ, ξ) = ξ : ξ + (B(v) : ξ)²` and
`B(v) : ξ = tr ξ + (4 / (n - 2)) ⟨v, ξ v⟩ / (1 + |v|²)`, where `⟨v, ξ v⟩` and its derivative
vanish at `v₀`. -/
theorem hasFDerivAt_coeff_of_apply_eq_zero {ξ : ℝ^n →L[ℝ] ℝ^n} {v₀ : ℝ^n}
    (hsymm : ∀ v w : ℝ^n, ⟪ξ v, w⟫_ℝ = ⟪v, ξ w⟫_ℝ) (h0 : ξ v₀ = 0) :
    HasFDerivAt (fun v : ℝ^n ↦ coeff n v ξ ξ) (0 : ℝ^n →L[ℝ] ℝ) v₀ := by
  -- `q(v) = ⟨v, ξ v⟩` has the derivative `w ↦ ⟨v₀, ξ w⟩ + ⟨w, ξ v₀⟩` at `v₀`, which is zero
  have hq : HasFDerivAt (fun v : ℝ^n ↦ ⟪v, ξ v⟫_ℝ) (0 : ℝ^n →L[ℝ] ℝ) v₀ := by
    refine ((hasFDerivAt_id v₀).inner ℝ ξ.hasFDerivAt).congr_fderiv ?_
    ext1 w
    have h1 : ⟪v₀, ξ w⟫_ℝ = 0 := by rw [← hsymm, h0, inner_zero_left]
    simp [h0, h1]
  -- `t(v) = (4 / (n - 2)) / (1 + |v|²)` is differentiable
  have ht : DifferentiableAt ℝ (fun v : ℝ^n ↦ 4 / ((n : ℝ) - 2) / (1 + ‖v‖ ^ 2)) v₀ := by
    have h1 : ContDiff ℝ 1 fun v : ℝ^n ↦ 1 + ‖v‖ ^ 2 := contDiff_const.add (contDiff_norm_sq ℝ)
    exact (contDiff_const.div h1 fun v ↦ by positivity).differentiable one_ne_zero v₀
  -- `g(v) = B(v) : ξ = tr ξ + t(v) q(v)` has the derivative `t(v₀) Dq(v₀) + q(v₀) Dt(v₀) = 0`
  have hg : HasFDerivAt (fun v : ℝ^n ↦ frob (weight n v) ξ) (0 : ℝ^n →L[ℝ] ℝ) v₀ := by
    simp only [frob_weight_left]
    refine ((ht.hasFDerivAt.fun_mul hq).const_add _).congr_fderiv ?_
    ext1 w
    simp [h0]
  -- `a(v)(ξ, ξ) = ξ : ξ + g(v)²` has the derivative `2 g(v₀) Dg(v₀) = 0`
  simp only [coeff]
  refine ((hg.fun_mul hg).const_add _).congr_fderiv ?_
  ext1 w
  simp

/-- **The derivative of the coefficients in `v` vanishes along `x / |x|`.** For `u(x) = x / |x|`
and every point `x`, the derivative of `v ↦ a(v)(∇u(x), ∇u(x))` at `v = u(x)` is zero, because
`∇u(x)` is self-adjoint and `∇u(x) u(x) = 0`. -/
theorem fderiv_coeff_radial (n : ℕ) (x : ℝ^n) :
    fderiv ℝ (fun v : ℝ^n ↦ coeff n v (radialGrad 1 x) (radialGrad 1 x)) (radial 1 x) = 0 :=
  (hasFDerivAt_coeff_of_apply_eq_zero (inner_radialGrad_comm 1 x)
    (radialGrad_one_apply_radial x)).fderiv

/-- **The map `x / |x|` satisfies the Euler equations of the integral of Giusti and Miranda.**
For `n ≥ 3`, every bounded open set `Ω` and every smooth `φ` with compact support in `Ω`,
`∫_Ω [2 a(u)(∇u, ∇φ) + ∂_v (a(v)(∇u, ∇u))|_{v = u} · φ] = 0` for `u(x) = x / |x|`, which is the
weak form of the Euler equations of `∫ a(v)(∇v, ∇v)`. The second term is zero at every point
(`fderiv_coeff_radial`), and the first is the weak equation of `isWeakSolution`. -/
@[answers "systems-analytic" : example]
theorem euler_lagrange (hn : 3 ≤ n) {Ω : Set (ℝ^n)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {φ : ℝ^n → ℝ^n} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
    ∫ x in Ω, (2 * coeff n (radial 1 x) (radialGrad 1 x) (fderiv ℝ φ x) +
      fderiv ℝ (fun v : ℝ^n ↦ coeff n v (radialGrad 1 x) (radialGrad 1 x)) (radial 1 x)
        (φ x)) = 0 := by
  -- the second summand is zero at every point, and the first is the weak equation
  simp only [fderiv_coeff_radial, zero_apply, add_zero]
  rw [integral_const_mul, (isWeakSolution hn hΩ hb).equation φ hφ hc hs, mul_zero]

/-! ## The theorem -/

/-- **The example of Giusti and Miranda (1968).** For every `n ≥ 3` let
`a(v)(ξ, η) = ξ : η + (B(v) : ξ)(B(v) : η)` with `B(v) = I + (4 / (n - 2)) v ⊗ v / (1 + |v|²)`, and
`u(x) = x / |x|`. Then

* every coefficient `v ↦ a(v)(ξ, η)` is analytic;
* for every measurable map `w` the coefficients `a(w(x))` are bilinear, measurable, elliptic with
  constant `1` and bounded by `1 + n + 8 / (n - 2) + 16 / (n - 2)²`;
* `u` is in `W^{1,2}` of the unit ball, with gradient `(I - x ⊗ x / |x|²) / |x|`, and
  `∫ a(u)(∇u, ∇φ) = 0` for every smooth `φ` with compact support in the ball;
* `u` satisfies the Euler equations of the integral `∫ a(v)(∇v, ∇v)` on the ball, in weak form;
* no function that agrees with `u` almost everywhere on a ball around the origin is continuous at
  the origin.

So a weak solution of the Euler equations of a regular integral whose integrand is analytic in
the map and its gradient can be discontinuous. The proof is the member `a = 1`, `c = 2 / (n - 2)`,
`γ = 1` of the family of `Elliptic.DeGiorgi.Family`, since `|u| = 1`, and the remark that the
term of the Euler equations that comes from the derivative of `B` vanishes along `u`. -/
@[answers "systems-analytic" : example]
theorem counterexample (n : ℕ) (hn : 3 ≤ n) :
    (∀ ξ η : ℝ^n →L[ℝ] ℝ^n, ContDiff ℝ ω fun v : ℝ^n ↦ coeff n v ξ η) ∧
      (∀ w : ℝ^n → ℝ^n, Measurable w → Legendre (fun x : ℝ^n ↦ coeff n (w x)) 1
        (1 + ((n : ℝ) + 8 / ((n : ℝ) - 2) + 16 / ((n : ℝ) - 2) ^ 2))) ∧
      IsWeakSolution (ball (0 : ℝ^n) 1) (fun x ↦ coeff n (radial 1 x)) (radial 1)
        (radialGrad 1) ∧
      (∀ φ : ℝ^n → ℝ^n, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball (0 : ℝ^n) 1 →
        ∫ x in ball (0 : ℝ^n) 1, (2 * coeff n (radial 1 x) (radialGrad 1 x) (fderiv ℝ φ x) +
          fderiv ℝ (fun v : ℝ^n ↦ coeff n v (radialGrad 1 x) (radialGrad 1 x)) (radial 1 x)
            (φ x)) = 0) ∧
      ∀ (v : ℝ^n → ℝ^n) (ε : ℝ), 0 < ε → v =ᵐ[volume.restrict (ball 0 ε)] radial 1 →
        ¬ContinuousAt v 0 :=
  ⟨contDiff_coeff n, fun _ hw ↦ legendre_comp hn hw,
    isWeakSolution hn isOpen_ball isBounded_ball,
    fun _ hφ hc hs ↦ euler_lagrange hn isOpen_ball isBounded_ball hφ hc hs,
    fun _ _ hε hv ↦ not_continuousAt_radial_one (by omega) hε hv⟩

end Elliptic.GiustiMiranda
