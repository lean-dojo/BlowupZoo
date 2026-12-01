/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import Elliptic.DeGiorgi.Family
import Questions.Elliptic

/-!
# De Giorgi's counterexample: a discontinuous solution of a linear elliptic system

## Motivation

Is every weak solution of a linear elliptic system with bounded measurable coefficients
continuous, as De Giorgi and Nash proved for one equation (the question `"systems-continuity"`)?
De Giorgi answered no in 1968, for every dimension `n ≥ 3`. So the theorem that settled Hilbert's
19th problem for one unknown function has no analogue for systems in these dimensions. His
coefficients are discontinuous at the origin, so this integrand is not one of Hilbert's analytic
ones: the examples with analytic and smooth integrands came later.

## The idea

Take the family of `Elliptic.DeGiorgi.Family` with `a = n - 2` and `c = n`: the coefficients are
`A(x)(ξ, η) = ξ : η + (b : ξ)(b : η)`, `b(x) = (n - 2) I + n x ⊗ x / |x|²`, those of the functional
`∫ |∇u|² + (b : ∇u)²`. For this choice the two numbers `κ` and `μ` of the family coincide, the
characteristic equation is `γ (γ - n) + (n - 1)² (n - 2γ)² = 0`, and
`γ = (n / 2) (1 - 1 / √((2n - 2)² + 1))` is a root of it, the one with `2γ < n`. So
`u(x) = x |x|^(-γ)` is in `W^{1,2}` of the unit ball, and `γ > 1` as soon as `n ≥ 3`, because
`√((2n - 2)² + 1) > 4`. So `u` solves the system, minimizes the functional, and
`|u(x)| = |x|^(1-γ)` is unbounded at the origin. In dimension two `γ = 1 - 1 / √5 < 1`, and the
same map is a continuous weak solution.

## Main results

* `Elliptic.DeGiorgi.exponent_char` (all `n`): the exponent solves the characteristic equation.
* `Elliptic.DeGiorgi.one_lt_exponent`, `Elliptic.DeGiorgi.two_mul_exponent_lt` (all `n ≥ 3`,
  all `n ≥ 1`): `1 < γ` and `2γ < n`.
* `Elliptic.DeGiorgi.legendre`, `Elliptic.DeGiorgi.le_of_legendre` (one example in each
  dimension `n ≥ 2`): the coefficients are elliptic with constant `1` and bounded by
  `1 + n² (n - 1)`, and no smaller bound holds.
* `Elliptic.DeGiorgi.isWeakSolution`, `Elliptic.DeGiorgi.isMinimizer` (one example in each
  dimension `n ≥ 2`, on every bounded open set): the weak solution and the minimizer.
* `Elliptic.DeGiorgi.counterexample` (one example in each dimension `n ≥ 3`): the theorem of the
  statement file `ComparatorChallenges/DeGiorgiCounterexample.lean`, on the unit ball.
* `Elliptic.DeGiorgi.not_continuousAt`, `Elliptic.DeGiorgi.not_local_bound` (one example in each
  dimension `n ≥ 3`): no representative is continuous at the origin, and the local bound of the
  supremum by the `L²` norm, which holds for one equation, fails for this system.
* `Elliptic.DeGiorgi.continuous_two` (one example, `n = 2`): in dimension two the map is
  continuous.
* `Elliptic.DeGiorgi.exponent_three_mem` (one example, `n = 3`): `1.1361 < γ < 1.1362`.

## Relations

`isWeakSolution`, `isMinimizer`, `unboundedNear`, `legendre` and `le_of_legendre` are the members
`a = n - 2`, `c = n` of `Elliptic.isWeakSolution_radial`, `Elliptic.isMinimizer_radial`,
`Elliptic.unboundedNear_radial`, `Elliptic.legendre_coeff` and `Elliptic.le_of_legendre_coeff`.
`counterexample` collects them on the unit ball, and the lemmas on the exponent check the
hypotheses of the family. `Elliptic.Constants` registers `exponent_three_mem` and `legendre` at
`n = 3` in the web of constants.

For one equation PDEAtlas proves the regularity that fails here:
`SobolevSpace.GraphSpace.exists_local_norm_le_sqrt_integral_sq` bounds the supremum of a weak
solution by its `L²` norm and
`SobolevSpace.GraphSpace.exists_holder_representative_of_homogeneous_weak_equation` gives a Hölder
continuous representative. Those theorems are about the weak solutions of one equation as
PDEAtlas defines them. No theorem here identifies that notion with `Elliptic.IsWeakSolution` for
`m = 1`, so the contrast is in words. `not_local_bound` states, for `Elliptic.IsWeakSolution`,
that the first bound has no analogue for this system.

## What stays open

De Giorgi's note could not be opened: the statement is the one that Mingione (2006) and
Podio Guidugli (1977) report. The example with coefficients that depend on the solution is that
of Giusti and Miranda, and `Elliptic.GiustiMiranda` proves the weak equation of their system. The
examples with integrands of the gradient alone (Nečas, Šverák and Yan, Mooney and Savin) are not
formalized. The link between the scalar theorems of PDEAtlas and `Elliptic.IsWeakSolution` for
`m = 1` is not proved.
-/

open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace

namespace Elliptic.DeGiorgi

variable {n : ℕ}

/-! ## The exponent -/

/-- The square root in De Giorgi's exponent is positive. -/
theorem root_pos (n : ℕ) : 0 < √((2 * (n : ℝ) - 2) ^ 2 + 1) :=
  Real.sqrt_pos.mpr (by positivity)

/-- **The exponent solves the characteristic equation** of the family with `a = n - 2`, `c = n`:
`γ (γ - n) + κ μ = 0`, where `κ = μ = (n - 1)(n - 2γ)`. With `t = 1 / √((2n - 2)² + 1)` the left
side is `(n² / 4) (t² ((2n - 2)² + 1) - 1)`. -/
theorem exponent_char (n : ℕ) :
    exponent n * (exponent n - n) +
      (((n : ℝ) - 2) * n + n - ((n : ℝ) - 2 + n) * exponent n) *
        ((n : ℝ) * (n - 1) - ((n : ℝ) - 2 + n) * exponent n) = 0 := by
  have hD : (0 : ℝ) ≤ (2 * (n : ℝ) - 2) ^ 2 + 1 := by positivity
  have hs := Real.mul_self_sqrt hD
  have hs0 := (root_pos n).ne'
  have ht : (√((2 * (n : ℝ) - 2) ^ 2 + 1))⁻¹ * (√((2 * (n : ℝ) - 2) ^ 2 + 1))⁻¹ *
      ((2 * (n : ℝ) - 2) ^ 2 + 1) = 1 := by
    nth_rewrite 3 [← hs]
    field_simp
  simp only [exponent, one_div]
  linear_combination ((n : ℝ) ^ 2 / 4) * ht

/-- For `n ≥ 2` the square root in the exponent is more than `1`. -/
theorem one_lt_root (hn : 2 ≤ n) : 1 < √((2 * (n : ℝ) - 2) ^ 2 + 1) := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact (Real.lt_sqrt (by norm_num)).mpr (by nlinarith)

/-- For `n ≥ 3` the square root in the exponent is more than `4`: it is at least `√17`. -/
theorem four_lt_root (hn : 3 ≤ n) : 4 < √((2 * (n : ℝ) - 2) ^ 2 + 1) := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  exact (Real.lt_sqrt (by norm_num)).mpr (by nlinarith)

/-- For `n ≥ 2` the exponent is positive. -/
theorem exponent_pos (hn : 2 ≤ n) : 0 < exponent n := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1 / √((2 * (n : ℝ) - 2) ^ 2 + 1) < 1 := by
    rw [div_lt_one (root_pos n)]
    exact one_lt_root hn
  exact mul_pos (by linarith) (by linarith)

/-- **Finite energy.** For `n ≥ 1`, `2γ < n`: the gradient `|x|^(-γ)` is square integrable near
the origin. -/
theorem two_mul_exponent_lt (hn : 1 ≤ n) : 2 * exponent n < n := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht : 0 < 1 / √((2 * (n : ℝ) - 2) ^ 2 + 1) := one_div_pos.mpr (root_pos n)
  simp only [exponent]
  nlinarith

/-- **The singularity.** For `n ≥ 3`, `1 < γ`: the map `x |x|^(-γ)` is unbounded at the origin.
Since `√((2n - 2)² + 1) > 4`, `γ > (n / 2)(3 / 4) ≥ 9 / 8`. -/
theorem one_lt_exponent (hn : 3 ≤ n) : 1 < exponent n := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have ht : 1 / √((2 * (n : ℝ) - 2) ^ 2 + 1) < 1 / 4 :=
    one_div_lt_one_div_of_lt (by norm_num) (four_lt_root hn)
  simp only [exponent]
  nlinarith

/-- In dimension three the exponent is `(3 / 2)(1 - 1 / √17)`, about `1.136`. -/
theorem exponent_three : exponent 3 = 3 / 2 * (1 - 1 / √17) := by
  simp only [exponent]
  norm_num

/-- In dimension three the exponent lies between `1.1361` and `1.1362`, because `√17` lies between
`4.1231` and `4.12311`. -/
theorem exponent_three_mem : 1.1361 < exponent 3 ∧ exponent 3 < 1.1362 := by
  rw [exponent_three]
  have h17 : (4.1231 : ℝ) < √17 ∧ √(17 : ℝ) < 4.12311 :=
    ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num),
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩
  have hlo := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 4.1231) h17.1
  have hhi := one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 17)) h17.2
  constructor <;> linarith

/-- In dimension two the exponent is `1 - 1 / √5`, which is less than `1`. -/
theorem exponent_two_lt_one : exponent 2 < 1 := by
  have h : 0 < 1 / √((2 * ((2 : ℕ) : ℝ) - 2) ^ 2 + 1) := one_div_pos.mpr (root_pos 2)
  simp only [exponent]
  push_cast at h ⊢
  linarith

/-! ## The coefficients -/

/-- For `n ≥ 2` the bound of the family at `a = n - 2`, `c = n` is `1 + n² (n - 1)`:
`(n - 2)² n + 2 (n - 2) n + n² = n² (n - 1)`, and `2 (n - 2) n + n² ≥ 0`. -/
theorem bound_eq (hn : 2 ≤ n) :
    1 + (((n : ℝ) - 2) ^ 2 * n + max (2 * ((n : ℝ) - 2) * n + (n : ℝ) ^ 2) 0) =
      1 + (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hmax : max (2 * ((n : ℝ) - 2) * n + (n : ℝ) ^ 2) 0 =
      2 * ((n : ℝ) - 2) * n + (n : ℝ) ^ 2 := max_eq_left (by nlinarith)
  rw [hmax]
  ring

/-- **De Giorgi's coefficients are elliptic and bounded.** For `n ≥ 2` the coefficients with
`b(x) = (n - 2) I + n x ⊗ x / |x|²` satisfy `|ξ|² ≤ A(x)(ξ, ξ)` and
`|A(x)(ξ, η)| ≤ (1 + n² (n - 1)) |ξ| |η|`: the case `a = n - 2`, `c = n` of
`Elliptic.legendre_coeff`, where `|b|² = n² (n - 1)` away from the origin. -/
theorem legendre (hn : 2 ≤ n) :
    Legendre (coeff (n := n) ((n : ℝ) - 2) n) 1 (1 + (n : ℝ) ^ 2 * ((n : ℝ) - 1)) :=
  bound_eq hn ▸ legendre_coeff ((n : ℝ) - 2) n

/-- **The bound `1 + n² (n - 1)` of De Giorgi's coefficients is the least one**, for `n ≥ 2`:
every bound `Lam` of `coeff (n - 2) n` is at least `1 + n² (n - 1)`. It is the case `a = n - 2`,
`c = n` of `Elliptic.le_of_legendre_coeff`. -/
theorem le_of_legendre (hn : 2 ≤ n) {lam Lam : ℝ}
    (h : Legendre (coeff (n := n) ((n : ℝ) - 2) n) lam Lam) :
    1 + (n : ℝ) ^ 2 * ((n : ℝ) - 1) ≤ Lam :=
  (bound_eq hn).symm.trans_le (le_of_legendre_coeff (by omega) h)

/-! ## The weak solution, the minimizer and the singularity -/

/-- **De Giorgi's map is a weak solution in every dimension `n ≥ 2`.** On every bounded open set
`Ω` of `ℝⁿ` the map `u(x) = x |x|^(-γ)`, `γ` De Giorgi's exponent, is in `W^{1,2}` and is a weak
solution of the system with De Giorgi's coefficients. It is the member `a = n - 2`, `c = n` of
`Elliptic.isWeakSolution_radial`. -/
@[answers "systems-family" : example]
theorem isWeakSolution (hn : 2 ≤ n) {Ω : Set (ℝ^n)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) :
    IsWeakSolution Ω (coeff ((n : ℝ) - 2) n) (radial (exponent n)) (radialGrad (exponent n)) :=
  isWeakSolution_radial hn (exponent_pos hn).ne' (two_mul_exponent_lt (by omega))
    (exponent_char n) hΩ hb

/-- **De Giorgi's map minimizes the energy** `∫ |∇v|² + (b : ∇v)²`, in every dimension `n ≥ 2`
and on every bounded open set `Ω`: on `Ω` and on every open subset `U`, among the maps `u + ψ`
with `ψ ∈ W₀^{1,2}(U)`. It is the member `a = n - 2`, `c = n` of `Elliptic.isMinimizer_radial`. -/
@[answers "systems-family" : example]
theorem isMinimizer (hn : 2 ≤ n) {Ω : Set (ℝ^n)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) :
    IsMinimizer Ω (coeff ((n : ℝ) - 2) n) (radialGrad (exponent n)) :=
  isMinimizer_radial hn (exponent_pos hn).ne' (two_mul_exponent_lt (by omega))
    (exponent_char n) hΩ hb

/-- **De Giorgi's map is unbounded at the origin for `n ≥ 3`**: on every ball around the origin
no bound holds almost everywhere. -/
@[answers "systems-family" : example]
theorem unboundedNear (hn : 3 ≤ n) : UnboundedNear (radial (n := n) (exponent n)) 0 :=
  unboundedNear_radial (by omega) (one_lt_exponent hn)

/-- **De Giorgi's counterexample (1968).** For every `n ≥ 3` let
`A(x)(ξ, η) = ξ : η + (b(x) : ξ)(b(x) : η)` with `b(x) = (n - 2) I + n x ⊗ x / |x|²`, and
`u(x) = x |x|^(-γ)` with `γ = (n / 2)(1 - 1 / √((2n - 2)² + 1))`. Then

* the coefficients are bilinear, measurable, elliptic with constant `1` and bounded by
  `1 + n² (n - 1)`, and they are symmetric;
* `u` is in `W^{1,2}` of the unit ball, with gradient `|x|^(-γ) (I - γ x ⊗ x / |x|²)`, and is a
  weak solution of `div (A ∇u) = 0` there;
* `u` minimizes `∫ A(∇v, ∇v)` on the ball and on every open subset `U`, among the maps `u + ψ`
  with `ψ ∈ W₀^{1,2}(U)`;
* `u` is essentially unbounded on every ball around the origin.

So the theorem of De Giorgi and Nash, that weak solutions of one elliptic equation with bounded
measurable coefficients are Hölder continuous, has no analogue for systems in dimension `n ≥ 3`.
That theorem is the
step that settled Hilbert's 19th problem for one unknown function. The coefficients here are
discontinuous at the origin, so the integrand is not one of Hilbert's analytic ones. The proof
specializes the family of `Elliptic.DeGiorgi.Family`: the exponent solves its characteristic
equation, `2γ < n` gives `W^{1,2}`, and `γ > 1` gives the singularity. -/
@[answers "systems-continuity" : example]
theorem counterexample (n : ℕ) (hn : 3 ≤ n) :
    Legendre (coeff (n := n) ((n : ℝ) - 2) n) 1 (1 + (n : ℝ) ^ 2 * ((n : ℝ) - 1)) ∧
      (∀ (x : ℝ^n) (ξ η : ℝ^n →L[ℝ] ℝ^n),
        coeff ((n : ℝ) - 2) n x ξ η = coeff ((n : ℝ) - 2) n x η ξ) ∧
      IsWeakSolution (ball (0 : ℝ^n) 1) (coeff ((n : ℝ) - 2) n) (radial (exponent n))
        (radialGrad (exponent n)) ∧
      IsMinimizer (ball (0 : ℝ^n) 1) (coeff ((n : ℝ) - 2) n) (radialGrad (exponent n)) ∧
      UnboundedNear (radial (n := n) (exponent n)) 0 :=
  ⟨legendre (by omega), coeff_symm _ _,
    isWeakSolution (by omega) isOpen_ball isBounded_ball,
    isMinimizer (by omega) isOpen_ball isBounded_ball, unboundedNear hn⟩

/-- **No representative of De Giorgi's map is continuous at the origin**, for `n ≥ 3`: a function
that agrees with `u` almost everywhere on a ball around the origin is not continuous there. So
the weak solution is discontinuous in the only sense that a Sobolev map allows. -/
@[answers "systems-continuity" : example]
theorem not_continuousAt (hn : 3 ≤ n) {v : ℝ^n → ℝ^n} {ε : ℝ} (hε : 0 < ε)
    (hv : v =ᵐ[volume.restrict (ball 0 ε)] radial (exponent n)) : ¬ContinuousAt v 0 :=
  (unboundedNear hn).not_continuousAt hε hv

/-- **The local bound of De Giorgi, Nash and Moser fails for systems.** For one equation a weak
solution is bounded on the half ball by a constant times its `L²` norm on the ball; PDEAtlas
proves it for its notion of a weak solution
(`SobolevSpace.GraphSpace.exists_local_norm_le_sqrt_integral_sq`). For De Giorgi's system in
dimension `n ≥ 3` no constant works: his solution has a finite `L²` norm and is unbounded on every
ball around the origin. -/
@[answers "systems-continuity" : example]
theorem not_local_bound (hn : 3 ≤ n) :
    ¬∃ C : ℝ, ∀ (u : ℝ^n → ℝ^n) (G : ℝ^n → ℝ^n →L[ℝ] ℝ^n),
      IsWeakSolution (ball (0 : ℝ^n) 1) (coeff ((n : ℝ) - 2) n) u G →
        ∀ᵐ x ∂volume.restrict (ball (0 : ℝ^n) (1 / 2)),
          ‖u x‖ ≤ C * √(∫ y in ball (0 : ℝ^n) 1, ‖u y‖ ^ 2) := by
  rintro ⟨C, hC⟩
  exact unboundedNear hn (1 / 2) (by norm_num) _
    (hC _ _ (isWeakSolution (by omega) isOpen_ball isBounded_ball))

/-- **In dimension two De Giorgi's map is continuous.** There `γ = 1 - 1 / √5 < 1`, so
`u(x) = x |x|^(1 / √5 - 1)` tends to zero at the origin. It is still a weak solution of the system
(`isWeakSolution` with `n = 2`): the counterexample needs `n ≥ 3`. -/
@[answers "systems-family" : example]
theorem continuous_two : Continuous (radial (n := 2) (exponent 2)) :=
  continuous_radial exponent_two_lt_one

end Elliptic.DeGiorgi

namespace Elliptic

attribute [answers "systems-family" : family] isWeakSolution_radial isMinimizer_radial
  unboundedNear_radial hasWeakGradient_radial legendre_coeff counterexample_radial
  not_continuousAt_radial continuous_radial

end Elliptic
