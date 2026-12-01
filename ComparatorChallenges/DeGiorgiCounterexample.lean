/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import Mathlib

/-!
# Comparator challenge: De Giorgi's discontinuous solution of a linear elliptic system

E. De Giorgi, *Un esempio di estremali discontinue per un problema variazionale di tipo
ellittico*, Boll. Un. Mat. Ital. (4) 1 (1968), 135–137. The note could not be opened for this
file (R1). As G. Mingione (2006, formulas (3.1) and (3.2)) and P. Podio Guidugli (1977, formulas
(3.1) to (3.7)) report its result: for `n ≥ 3` the map

  `u(x) = x |x|^(-γ)`,  `γ = (n / 2) (1 - 1 / √((2n - 2)² + 1))`,

is an extremal of the integral

  `∫_{B₁} |∇u|² + ((n - 2) ∑ᵢ ∂ᵢuⁱ + n ∑ᵢⱼ (xᵢ xⱼ / |x|²) ∂ᵢuʲ)² dx`

on the unit ball `B₁` of `ℝⁿ`. It is in `W^{1,2}(B₁; ℝⁿ)`, solves the Euler–Lagrange system, which
is a linear elliptic system `div (A ∇u) = 0` with bounded measurable coefficients, minimizes the
integral, and is neither continuous nor bounded at the origin. So the theorem of De Giorgi and
Nash, that weak solutions of one elliptic equation with bounded measurable coefficients are
Hölder continuous, has no analogue for systems in dimension `n ≥ 3`. That theorem is the step that
settled Hilbert's 19th problem for one unknown function. The coefficients here are discontinuous
at the origin, so the integrand is not one of Hilbert's analytic ones: the examples with analytic
and smooth integrands came later (Giusti and Miranda; Nečas; Šverák and Yan).

The file imports only Mathlib. Every notion is defined here: the Frobenius pairing of matrices,
a coefficient field with its ellipticity, the weak gradient on an open set, a weak solution in
`W^{1,2}`, the space `W₀^{1,2}` of a set, a minimizer of the energy, a map that is essentially
unbounded near a point, and the explicit map, gradient and coefficients. The gradient of
`u : ℝⁿ → ℝᵐ` at a point is a linear map `ℝⁿ → ℝᵐ`, and the entry `∂ᵢuʲ` is the `j`-th component
of its value on the `i`-th unit vector.

## Readings

* (R1) The source. De Giorgi's note could not be opened, so its theorem number and its own
  wording are not given here. The functional, the exponent and the dimensions `n ≥ 3` are printed
  by G. Mingione, *Regularity of minima: an invitation to the dark side of the calculus of
  variations*, Appl. Math. 51 (2006), 355–426, Section 3.1, formulas (3.1) and (3.2), p. 368, with
  the ball, the class `W^{1,2}(B₁; ℝⁿ)` and the minimality, and by P. Podio Guidugli, *De
  Giorgi's counterexample in elasticity*, Quart. Appl. Math. 34 (1977), 411–419, Section 3,
  formulas (3.1), (3.5) and (3.7), pp. 412–413, with the notion of an extremal, (3.3) and (3.4),
  and the sentence that `u` is neither continuous nor bounded at the origin. J. Souček, *Singular
  solutions to linear elliptic systems*, Comment. Math. Univ. Carolin. 25 (1984), 273–281, p. 273,
  says the same of the solution. These three were opened.
* (R2) The coefficients. With `b(x) = (n - 2) I + n x ⊗ x / |x|²` the integrand is
  `|∇u|² + (b : ∇u)²`, so the bilinear form of the Euler–Lagrange system is
  `A(x)(ξ, η) = ξ : η + (b(x) : ξ)(b(x) : η)`: `coeff (n - 2) n` below. The definitions keep the two
  numbers of `b` and the exponent as parameters, and the theorem takes De Giorgi's values. For
  `a ≠ 0` the family with two numbers is that of Podio Guidugli, formulas (3.8) to (3.17): his
  `C = 1 + c B ⊗ B` with `B = 1 + b P` and `c > 0` is `coeff a c'` with `a² = c` and `c' = a b`.
* (R3) Ellipticity. The sources say that the coefficients are measurable and bounded. The theorem
  states the Legendre condition `|ξ|² ≤ A(x)(ξ, ξ)` for all matrices, the bound
  `|A(x)(ξ, η)| ≤ (1 + n² (n - 1)) |ξ| |η|` in the Frobenius norm, measurability of every
  coefficient, and symmetry. The two constants are computed here; the sources do not print them.
* (R4) Extremal. In Podio Guidugli's account De Giorgi calls `u` an extremal when `u ∈ H¹` and
  `∫ A(∇u, ∇v) = 0` for every `v` in a class of smooth fields: those that vanish on the boundary
  with their gradients of every order. `IsWeakSolution` states the equation for the smooth `v`
  with compact support in the ball, with the weak gradient named: it is
  `|x|^(-γ) (I - γ x ⊗ x / |x|²)`, and the theorem states that this matrix field is the weak
  gradient on the ball, the origin included. The two classes of `v` have the same closure in
  `H¹`, the space `W₀^{1,2}` of the ball; this standard fact is not part of the statement.
* (R5) Minimizer. Mingione writes that `u` locally minimizes the integral, which in his survey
  means `F(u, A) ≤ F(v, A)` whenever `A` lies compactly in the domain and `u - v ∈ W₀^{1,2}(A)`.
  `IsMinimizer` states this for every open subset `U` of the ball, the ball itself included: the
  energy of `u` on `U` is at most that of `u + ψ` for every `ψ ∈ W₀^{1,2}(U; ℝⁿ)`. Here
  `W₀^{1,2}(U)` is the closure of the smooth maps with compact support in `U` (`MemH10`): `ψ` and
  its gradient `H` are limits in `L²(U)` of such maps and of their gradients. Podio Guidugli also
  states, (3.12), that `u` is the only minimizer among the maps with the boundary values of the
  identity. The theorem states neither uniqueness nor that `u - x` is in `W₀^{1,2}` of the ball:
  it gives the minimality among the maps `u + ψ`.
* (R6) Discontinuous. A map in `W^{1,2}` is a class of maps that agree almost everywhere.
  `UnboundedNear u 0` says that on every ball around the origin no bound for `|u|` holds almost
  everywhere, so every map of the class is unbounded near the origin and none is continuous there.
* (R7) The origin. Lean's division gives `b(0) = (n - 2) I` and its powers give the gradient the
  value `0` at the origin. One point has measure zero, so neither value matters.

All problem-specific definitions are included here. The theorem's proof is the intentional
Comparator challenge placeholder.
-/

open MeasureTheory Set Metric Filter
open scoped ContDiff InnerProductSpace Topology

namespace Elliptic

/-- `ℝ^n` is `EuclideanSpace ℝ (Fin n)`, in this file only. -/
local notation "ℝ^" n:max => EuclideanSpace ℝ (Fin n)

/-- The Frobenius pairing `ξ : η = ∑ᵢ ⟨ξ eᵢ, η eᵢ⟩` of two `m × n` matrices, written as linear
maps `ℝⁿ → ℝᵐ`. For gradients it is `∇u : ∇v = ∑ᵢⱼ ∂ᵢuʲ ∂ᵢvʲ`. -/
noncomputable def frob {n m : ℕ} (ξ η : (ℝ^n) →L[ℝ] ℝ^m) : ℝ :=
  ∑ i, ⟪ξ (EuclideanSpace.single i 1), η (EuclideanSpace.single i 1)⟫_ℝ

/-- The coefficients of a linear system in divergence form for maps `ℝⁿ → ℝᵐ`: at each point a
function of two matrices, which `Elliptic.Legendre` asks to be bilinear. In indices,
`A x ξ η = ∑ A^{αβ}_{ij}(x) ξ^i_α η^j_β`. -/
abbrev Coeff (n m : ℕ) : Type :=
  (ℝ^n) → ((ℝ^n) →L[ℝ] ℝ^m) → ((ℝ^n) →L[ℝ] ℝ^m) → ℝ

/-- The coefficients `A` are bilinear at every point, measurable, elliptic in the sense of
Legendre with constant `lam`, and bounded by `Lam`:
`lam |ξ|² ≤ A(x)(ξ, ξ)` and `|A(x)(ξ, η)| ≤ Lam |ξ| |η|` for all matrices, with the Frobenius norm.
This is the Legendre condition: it asks the lower bound for all matrices, not only for those of
rank one. -/
structure Legendre {n m : ℕ} (A : Coeff n m) (lam Lam : ℝ) : Prop where
  /-- `A(x)` is additive in its first argument. -/
  add_left : ∀ x ξ₁ ξ₂ η, A x (ξ₁ + ξ₂) η = A x ξ₁ η + A x ξ₂ η
  /-- `A(x)` is homogeneous in its first argument. -/
  smul_left : ∀ x (t : ℝ) ξ η, A x (t • ξ) η = t * A x ξ η
  /-- `A(x)` is additive in its second argument. -/
  add_right : ∀ x ξ η₁ η₂, A x ξ (η₁ + η₂) = A x ξ η₁ + A x ξ η₂
  /-- `A(x)` is homogeneous in its second argument. -/
  smul_right : ∀ x (t : ℝ) ξ η, A x ξ (t • η) = t * A x ξ η
  /-- Every coefficient is a measurable function of the point. -/
  measurable : ∀ ξ η, Measurable fun x ↦ A x ξ η
  /-- Ellipticity: `lam |ξ|² ≤ A(x)(ξ, ξ)`. -/
  lower : ∀ x ξ, lam * frob ξ ξ ≤ A x ξ ξ
  /-- Boundedness: `|A(x)(ξ, η)| ≤ Lam |ξ| |η|`. -/
  upper : ∀ x ξ η, |A x ξ η| ≤ Lam * (√(frob ξ ξ) * √(frob η η))

/-- `G` is the weak gradient of `u` on the open set `Ω`: both are locally integrable on `Ω`, and
`∫_Ω ∂ᵢφ u = -∫_Ω φ G eᵢ` for every smooth `φ` with compact support in `Ω` and every coordinate
direction `eᵢ`. The definition is meant for an open `Ω`: a set with empty interior carries no such
`φ` but zero. -/
structure HasWeakGradient {n m : ℕ} (Ω : Set (ℝ^n)) (u : (ℝ^n) → ℝ^m)
    (G : (ℝ^n) → (ℝ^n) →L[ℝ] ℝ^m) : Prop where
  /-- `u` is locally integrable on `Ω`. -/
  locallyIntegrable : LocallyIntegrableOn u Ω
  /-- `G` is locally integrable on `Ω`. -/
  locallyIntegrable_gradient : LocallyIntegrableOn G Ω
  /-- Integration by parts against every test function, in every coordinate direction. -/
  integral_eq : ∀ φ : (ℝ^n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ i : Fin n, ∫ x in Ω, fderiv ℝ φ x (EuclideanSpace.single i 1) • u x =
      -∫ x in Ω, φ x • G x (EuclideanSpace.single i 1)

/-- `u` is a weak solution of the system `div (A ∇u) = 0` on `Ω`, with gradient `G`: `u` is in
`W^{1,2}(Ω; ℝᵐ)` with weak gradient `G`, and `∫_Ω A(x)(G, ∇φ) dx = 0` for every smooth
`φ : ℝⁿ → ℝᵐ` with compact support in `Ω`. The integrand is asked to be integrable, so the
equation is not an equation between default values. -/
structure IsWeakSolution {n m : ℕ} (Ω : Set (ℝ^n)) (A : Coeff n m) (u : (ℝ^n) → ℝ^m)
    (G : (ℝ^n) → (ℝ^n) →L[ℝ] ℝ^m) : Prop where
  /-- `G` is the weak gradient of `u` on `Ω`. -/
  weakGradient : HasWeakGradient Ω u G
  /-- `u` is square integrable on `Ω`. -/
  memLp : MemLp u 2 (volume.restrict Ω)
  /-- The gradient is square integrable on `Ω`. -/
  memLp_gradient : MemLp G 2 (volume.restrict Ω)
  /-- The integrand of the weak equation is integrable. -/
  integrable : ∀ φ : (ℝ^n) → ℝ^m, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    IntegrableOn (fun x ↦ A x (G x) (fderiv ℝ φ x)) Ω
  /-- The weak equation. -/
  equation : ∀ φ : (ℝ^n) → ℝ^m, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ x in Ω, A x (G x) (fderiv ℝ φ x) = 0

/-- `ψ` is in `W₀^{1,2}(U; ℝᵐ)` with gradient `H`: both are square integrable on `U`, and they are
the limits in `L²(U)` of smooth maps with compact support in `U` and of their gradients. -/
def MemH10 {n m : ℕ} (U : Set (ℝ^n)) (ψ : (ℝ^n) → ℝ^m) (H : (ℝ^n) → (ℝ^n) →L[ℝ] ℝ^m) : Prop :=
  MemLp ψ 2 (volume.restrict U) ∧ MemLp H 2 (volume.restrict U) ∧
    ∃ φ : ℕ → (ℝ^n) → ℝ^m,
      (∀ k, ContDiff ℝ ∞ (φ k) ∧ HasCompactSupport (φ k) ∧ tsupport (φ k) ⊆ U) ∧
      Tendsto (fun k ↦ eLpNorm (fun x ↦ ψ x - φ k x) 2 (volume.restrict U)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ eLpNorm (fun x ↦ H x - fderiv ℝ (φ k) x) 2 (volume.restrict U)) atTop (𝓝 0)

/-- A map with gradient `G` minimizes the energy `∫ A(x)(∇v, ∇v) dx` on `Ω`: on every open
`U ⊆ Ω` the energy of `u` is finite and at most that of `u + ψ`, for every `ψ ∈ W₀^{1,2}(U; ℝᵐ)`
with gradient `H`. With `U = Ω` the competitors are the maps `u + ψ`, which have the boundary
values of `u`, and with `U` compactly inside `Ω` this is a local minimizer in the usual sense. -/
structure IsMinimizer {n m : ℕ} (Ω : Set (ℝ^n)) (A : Coeff n m)
    (G : (ℝ^n) → (ℝ^n) →L[ℝ] ℝ^m) : Prop where
  /-- The energy density of `u` is integrable. -/
  integrable : IntegrableOn (fun x ↦ A x (G x) (G x)) Ω
  /-- The energy density of `u + ψ` is integrable on `U`. -/
  integrable_add : ∀ U ⊆ Ω, IsOpen U → ∀ ψ H, MemH10 U ψ H →
    IntegrableOn (fun x ↦ A x (G x + H x) (G x + H x)) U
  /-- On `U` the energy of `u` is at most that of `u + ψ`. -/
  le : ∀ U ⊆ Ω, IsOpen U → ∀ ψ H, MemH10 U ψ H →
    ∫ x in U, A x (G x) (G x) ≤ ∫ x in U, A x (G x + H x) (G x + H x)

/-- `u` is essentially unbounded on every ball around `x₀`: no bound holds almost everywhere on
any of them. So no function that agrees with `u` almost everywhere is bounded near `x₀`, and none
is continuous at `x₀`. -/
def UnboundedNear {n m : ℕ} (u : (ℝ^n) → ℝ^m) (x₀ : ℝ^n) : Prop :=
  ∀ ε > 0, ∀ M : ℝ, ¬ ∀ᵐ x ∂volume.restrict (ball x₀ ε), ‖u x‖ ≤ M

/-- The matrix `x ⊗ x`, which sends `h` to `⟨x, h⟩ x`: Mathlib's rank-one operator of `x` and
`x`. -/
noncomputable def outer {n : ℕ} (x : ℝ^n) : (ℝ^n) →L[ℝ] ℝ^n :=
  InnerProductSpace.rankOne ℝ x x

/-- The map `u(x) = x |x|^(-γ)`. -/
noncomputable def radial {n : ℕ} (γ : ℝ) (x : ℝ^n) : ℝ^n :=
  ‖x‖ ^ (-γ) • x

/-- The gradient of `x |x|^(-γ)` away from the origin: `|x|^(-γ) (I - γ x ⊗ x / |x|²)`. -/
noncomputable def radialGrad {n : ℕ} (γ : ℝ) (x : ℝ^n) : (ℝ^n) →L[ℝ] ℝ^n :=
  ‖x‖ ^ (-γ) • (ContinuousLinearMap.id ℝ (ℝ^n) - (γ / ‖x‖ ^ 2) • outer x)

/-- The matrix `b(x) = a I + c x ⊗ x / |x|²`. De Giorgi's is the one with `a = n - 2`, `c = n`. -/
noncomputable def weight {n : ℕ} (a c : ℝ) (x : ℝ^n) : (ℝ^n) →L[ℝ] ℝ^n :=
  a • ContinuousLinearMap.id ℝ (ℝ^n) + (c / ‖x‖ ^ 2) • outer x

/-- The coefficients `A(x)(ξ, η) = ξ : η + (b(x) : ξ)(b(x) : η)` with `b = a I + c x ⊗ x / |x|²`:
those of the functional `∫ |∇u|² + (b : ∇u)²`. De Giorgi's are `coeff (n - 2) n`. -/
noncomputable def coeff {n : ℕ} (a c : ℝ) : Coeff n n :=
  fun x ξ η ↦ frob ξ η + frob (weight a c x) ξ * frob (weight a c x) η

/-- De Giorgi's exponent `γ(n) = (n / 2) (1 - 1 / √((2n - 2)² + 1))`. -/
noncomputable def DeGiorgi.exponent (n : ℕ) : ℝ :=
  n / 2 * (1 - 1 / √((2 * n - 2) ^ 2 + 1))

namespace DeGiorgi

/-- **De Giorgi's counterexample (1968).** For every `n ≥ 3`, with
`A(x)(ξ, η) = ξ : η + (b(x) : ξ)(b(x) : η)`, `b(x) = (n - 2) I + n x ⊗ x / |x|²`, and
`u(x) = x |x|^(-γ)`, `γ = (n / 2)(1 - 1 / √((2n - 2)² + 1))`: the coefficients are bilinear,
measurable, elliptic with constant `1`, bounded by `1 + n² (n - 1)` and symmetric (R3); `u` is in
`W^{1,2}` of the unit ball and is a weak solution of `div (A ∇u) = 0` there (R4); `u` minimizes
the energy on every open subset `U` of the ball among the maps `u + ψ`, `ψ ∈ W₀^{1,2}(U)` (R5);
and `u` is essentially unbounded on every ball around the origin (R6). -/
theorem counterexample (n : ℕ) (hn : 3 ≤ n) :
    Legendre (coeff (n := n) ((n : ℝ) - 2) n) 1 (1 + (n : ℝ) ^ 2 * ((n : ℝ) - 1)) ∧
      (∀ (x : ℝ^n) (ξ η : ℝ^n →L[ℝ] ℝ^n),
        coeff ((n : ℝ) - 2) n x ξ η = coeff ((n : ℝ) - 2) n x η ξ) ∧
      IsWeakSolution (ball (0 : ℝ^n) 1) (coeff ((n : ℝ) - 2) n) (radial (exponent n))
        (radialGrad (exponent n)) ∧
      IsMinimizer (ball (0 : ℝ^n) 1) (coeff ((n : ℝ) - 2) n) (radialGrad (exponent n)) ∧
      UnboundedNear (radial (n := n) (exponent n)) 0 := by
  sorry

end DeGiorgi

end Elliptic
