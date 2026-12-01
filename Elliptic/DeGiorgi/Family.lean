/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import Elliptic.Radial
import Elliptic.System

/-!
# The family of De Giorgi's example: `x |x|^(-γ)` solves a system with coefficients `a`, `c`

## Motivation

For which numbers `a`, `c` and `γ` is the map `u(x) = x |x|^(-γ)` a weak solution of the system
with coefficients `A(x)(ξ, η) = ξ : η + (b(x) : ξ)(b(x) : η)`, `b(x) = a I + c x ⊗ x / |x|²`, and
when is it discontinuous?

## The idea

The gradient is `∇u = |x|^(-γ) (I - γ x ⊗ x / |x|²)`. Its pairing with `b` is a multiple of
`|x|^(-γ)`: `b : ∇u = κ |x|^(-γ)` with `κ = a n + c - (a + c) γ`. Since `x ⊗ x / |x|²` is a
combination of `I` and `∇u`, the matrix `A ∇u` is one too, and for every matrix `ξ`

`γ A(x)(∇u, ξ) = (γ - κ c) ∇u : ξ + κ (a γ + c) |x|^(-γ) tr ξ`.

For `ξ = ∇φ` the first integral is `∫ tr ∇u div φ = (n - γ) ∫ |x|^(-γ) div φ`, by the identity
`∫ ∇u : ∇φ = ∫ div u div φ` of a symmetric weak gradient. So `γ ∫ A(∇u, ∇φ)` is the number
`(γ - κ c)(n - γ) + κ (a γ + c)` times `∫ |x|^(-γ) div φ`, and that number is
`-(γ (γ - n) + κ μ)` with `μ = c (n - 1) - (a + c) γ`. The weak equation holds as soon as this
characteristic equation does. No second derivative of `u` enters, and the origin needs no
separate argument beyond the weak gradient. The map is in `W^{1,2}` for `2γ < n` and has no
continuous representative at the origin for `γ ≥ 1`.

## Main results

* `Elliptic.legendre_coeff` (family): for all `a`, `c` the coefficients are bilinear,
  measurable, elliptic with constant `1` and bounded by `1 + a² n + max (2ac + c²) 0`.
  `Elliptic.le_of_legendre_coeff` (family): no smaller bound holds.
* `Elliptic.coeff_radialGrad` (family): the pointwise identity above, at every point.
* `Elliptic.integral_coeff_radialGrad_eq_zero` (family): the weak equation on every open set, for
  `n ≥ 2`, `γ ≠ 0`, `γ < n` and the characteristic equation.
* `Elliptic.isWeakSolution_radial`, `Elliptic.isMinimizer_radial` (family): for `2γ < n` and a
  bounded open set, `u` is a weak solution in `W^{1,2}` and minimizes the energy among the maps
  with its boundary values.
* `Elliptic.counterexample_radial` (family): for `1 ≤ γ`, `2γ < n` and the characteristic
  equation, all of it at once, with no representative of `u` continuous at the origin.

## Relations

Uses `Elliptic.hasWeakGradient_radial`, `Elliptic.memLp_radial`, `Elliptic.memLp_radialGrad`,
`Elliptic.not_continuousAt_radial` (`Elliptic.Radial`),
`Elliptic.HasWeakGradient.integral_frob_eq` (`Elliptic.WeakGradient`) and
`Elliptic.legendre_of_weight`, `Elliptic.Legendre.integrable`,
`Elliptic.IsWeakSolution.isMinimizer` (`Elliptic.System`). `Elliptic.DeGiorgi.Counterexample`
takes `a = n - 2`, `c = n` and De Giorgi's exponent, and `Elliptic.GiustiMiranda` takes `a = 1`,
`c = 2 / (n - 2)` and `γ = 1`.

For `a ≠ 0` the family is that of P. Podio Guidugli, *De Giorgi's counterexample in elasticity*,
Quart. Appl. Math. 34 (1977), 411–419, formulas (3.8) to (3.17). His `C = 1 + c B ⊗ B` with
`B = 1 + b P` and `c > 0` is `coeff a c'` here with `a² = c` and `c' = a b`, and his exponent is
`α = -γ`. His (3.14) gives the two roots of the characteristic equation, his (3.15) is `2γ < n`
and his (3.16) is `γ ≥ 1`. The members with `a = 0` are not in his family. He states the result
with the words "by routine calculations"; the proofs here are written for this library.

## What stays open

The case `γ = 0` is the identity map, which solves the system when `κ μ = 0`; the proof here
divides by `γ` and leaves it out. The characteristic equation is sufficient; that it is necessary
for a weak solution is not proved. That `1` is the largest ellipticity constant is not proved
either. Podio Guidugli also states, (3.12), that the minimizer with
given boundary values is unique; `Elliptic.IsWeakSolution.integral_add_eq` reduces this to the
inequality of Poincaré, which is not proved here.
-/

open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace

namespace Elliptic

variable {n : ℕ} {a c γ : ℝ}

/-! ## The coefficients -/

/-- The coefficients are symmetric: `A(x)(ξ, η) = A(x)(η, ξ)`. -/
theorem coeff_symm (a c : ℝ) (x : ℝ^n) (ξ η : ℝ^n →L[ℝ] ℝ^n) :
    coeff a c x ξ η = coeff a c x η ξ := by
  simp only [coeff]
  rw [frob_comm ξ η, mul_comm]

/-- `b(x) : ξ = a tr ξ + c ⟨x, ξ x⟩ / |x|²`. -/
theorem frob_weight_left (a c : ℝ) (x : ℝ^n) (ξ : ℝ^n →L[ℝ] ℝ^n) :
    frob (weight a c x) ξ =
      a * frob (ContinuousLinearMap.id ℝ (ℝ^n)) ξ + c / ‖x‖ ^ 2 * ⟪x, ξ x⟫_ℝ := by
  rw [weight, frob_add_left, frob_smul_left, frob_smul_left, frob_outer_left]

/-- `|b(x)|² = a² n + 2 a c' + c'²` with `c' = c |x|² / |x|²`, which is `c` away from the origin
and `0` at the origin: bilinearity and the three pairings of `I` and `x ⊗ x`. -/
theorem frob_weight_self (a c : ℝ) (x : ℝ^n) :
    frob (weight a c x) (weight a c x) =
      a ^ 2 * n + 2 * a * (c / ‖x‖ ^ 2 * ‖x‖ ^ 2) + (c / ‖x‖ ^ 2 * ‖x‖ ^ 2) ^ 2 := by
  simp only [weight, frob_add_left, frob_add_right, frob_smul_left, frob_smul_right, frob_id_id,
    frob_id_outer, frob_outer_id, frob_outer_outer]
  ring

/-- `|b(x)|² ≤ a² n + max (2ac + c²) 0` at every point. -/
theorem frob_weight_self_le (a c : ℝ) (x : ℝ^n) :
    frob (weight a c x) (weight a c x) ≤ a ^ 2 * n + max (2 * a * c + c ^ 2) 0 := by
  rw [frob_weight_self]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hr : ‖x‖ ^ 2 ≠ 0 := by positivity
    rw [div_mul_cancel₀ c hr]
    linarith [le_max_left (2 * a * c + c ^ 2) 0]

/-- **The coefficients of the family are elliptic and bounded.** For all `a` and `c` the form
`A(x)(ξ, η) = ξ : η + (b(x) : ξ)(b(x) : η)` is bilinear, measurable in `x`, satisfies
`|ξ|² ≤ A(x)(ξ, ξ)`, and `|A(x)(ξ, η)| ≤ (1 + a² n + max (2ac + c²) 0) |ξ| |η|`. It is the case
`b = a I + c x ⊗ x / |x|²` of `Elliptic.legendre_of_weight`, with
`|b(x)|² ≤ a² n + max (2ac + c²) 0`. No continuity of the coefficients is used. -/
theorem legendre_coeff (a c : ℝ) :
    Legendre (coeff (n := n) a c) 1 (1 + (a ^ 2 * n + max (2 * a * c + c ^ 2) 0)) := by
  have hdiv : Measurable fun x : ℝ^n ↦ c / ‖x‖ ^ 2 :=
    measurable_const.div (measurable_norm.pow_const 2)
  have hmeas : ∀ ξ : ℝ^n →L[ℝ] ℝ^n, Measurable fun x : ℝ^n ↦ frob (weight a c x) ξ := by
    intro ξ
    have hinner : Measurable fun x : ℝ^n ↦ ⟪x, ξ x⟫_ℝ :=
      (continuous_id.inner ξ.continuous).measurable
    simp only [frob_weight_left]
    exact measurable_const.add (hdiv.mul hinner)
  exact legendre_of_weight hmeas (frob_weight_self_le a c)

/-- Every bound `Lam` of the coefficients `coeff a c` is at least `1 + |b(x)|²`, at each point
`x`, for `n ≥ 1`: when `b(x) ≠ 0` the quotient `A(x)(b, b) / |b|²` is `1 + |b|²`, and when
`b(x) = 0` the identity matrix gives `A(x)(I, I) / |I|² ≥ 1`. -/
theorem one_add_frob_weight_self_le (hn : 1 ≤ n) {lam Lam : ℝ}
    (h : Legendre (coeff (n := n) a c) lam Lam) (x : ℝ^n) :
    1 + frob (weight a c x) (weight a c x) ≤ Lam := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨K, hK⟩ : ∃ K : ℝ, frob (weight a c x) (weight a c x) = K := ⟨_, rfl⟩
  rw [hK]
  have hK0 : 0 ≤ K := hK ▸ frob_self_nonneg _
  rcases hK0.eq_or_lt with h0 | hpos
  · -- `|b|² = 0`: test with the identity matrix, `n ≤ A(I, I) ≤ Lam n`
    have hu := h.upper x (ContinuousLinearMap.id ℝ (ℝ^n)) (ContinuousLinearMap.id ℝ (ℝ^n))
    simp only [coeff, frob_id_id] at hu
    rw [Real.mul_self_sqrt (Nat.cast_nonneg n)] at hu
    have h1 := le_abs_self ((n : ℝ) + frob (weight a c x) (ContinuousLinearMap.id ℝ (ℝ^n)) *
      frob (weight a c x) (ContinuousLinearMap.id ℝ (ℝ^n)))
    have h2 := mul_self_nonneg (frob (weight a c x) (ContinuousLinearMap.id ℝ (ℝ^n)))
    nlinarith
  · -- test with `b(x)` itself: `|b|² + |b|⁴ ≤ Lam |b|²`
    have hu := h.upper x (weight a c x) (weight a c x)
    simp only [coeff, hK] at hu
    rw [Real.mul_self_sqrt hK0, abs_of_nonneg (by positivity)] at hu
    nlinarith

/-- **The bound of `legendre_coeff` is the least one.** For `n ≥ 1`, every bound `Lam` of the
coefficients `coeff a c` is at least `1 + a² n + max (2ac + c²) 0`: this is `1 + |b(x)|²` at a
point `x ≠ 0` or at the origin, whichever is larger. When `2ac + c² < 0` the larger value is the
one at the origin alone, where Lean's division gives `b(0) = a I`; almost everywhere the
coefficients are then bounded by `1 + a² n + 2ac + c²`. For De Giorgi's numbers and for those of
Giusti and Miranda `2ac + c² > 0`, and the origin plays no part. -/
theorem le_of_legendre_coeff (hn : 1 ≤ n) {lam Lam : ℝ}
    (h : Legendre (coeff (n := n) a c) lam Lam) :
    1 + (a ^ 2 * n + max (2 * a * c + c ^ 2) 0) ≤ Lam := by
  obtain ⟨x, hxn⟩ : ∃ x : ℝ^n, ‖x‖ = 1 :=
    ⟨EuclideanSpace.single (⟨0, by omega⟩ : Fin n) 1, by simp⟩
  have h1 := one_add_frob_weight_self_le hn h x
  have h0 := one_add_frob_weight_self_le hn h (0 : ℝ^n)
  rw [frob_weight_self, hxn] at h1
  rw [frob_weight_self, norm_zero] at h0
  norm_num at h1 h0
  rcases max_cases (2 * a * c + c ^ 2) 0 with ⟨hm, -⟩ | ⟨hm, -⟩ <;> rw [hm] <;> linarith

/-! ## The gradient against the coefficients -/

/-- `b(x) : ∇u(x) = κ |x|^(-γ)` with `κ = a n + c - (a + c) γ`, for `x ≠ 0`. -/
theorem frob_weight_radialGrad (a c γ : ℝ) {x : ℝ^n} (hx : x ≠ 0) :
    frob (weight a c x) (radialGrad γ x) = (a * n + c - (a + c) * γ) * ‖x‖ ^ (-γ) := by
  have hr : ‖x‖ ^ 2 ≠ 0 := by positivity
  rw [frob_weight_left, frob_id_radialGrad γ hx, radialGrad_apply_self γ hx, inner_smul_right,
    real_inner_self_eq_norm_sq]
  field_simp
  ring

/-- **The matrix `A ∇u` is a combination of `∇u` and `|x|^(-γ) I`.** For `γ ≠ 0`, every point `x`
and every matrix `ξ`,
`γ A(x)(∇u, ξ) = (γ - κ c) ∇u : ξ + κ (a γ + c) |x|^(-γ) tr ξ`, `κ = a n + c - (a + c) γ`.
Away from the origin this is algebra with `b : ∇u = κ |x|^(-γ)` and
`γ x ⊗ x / |x|² = I - |x|^γ ∇u`; at the origin both sides vanish. -/
theorem coeff_radialGrad (hγ : γ ≠ 0) (a c : ℝ) (x : ℝ^n) (ξ : ℝ^n →L[ℝ] ℝ^n) :
    γ * coeff a c x (radialGrad γ x) ξ =
      (γ - (a * n + c - (a + c) * γ) * c) * frob (radialGrad γ x) ξ +
        (a * n + c - (a + c) * γ) * (a * γ + c) *
          (‖x‖ ^ (-γ) * frob (ContinuousLinearMap.id ℝ (ℝ^n)) ξ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [coeff, radialGrad_zero hγ, Real.zero_rpow (neg_ne_zero.mpr hγ)]
  · have h1 : frob (radialGrad γ x) ξ = ‖x‖ ^ (-γ) *
        (frob (ContinuousLinearMap.id ℝ (ℝ^n)) ξ - γ / ‖x‖ ^ 2 * ⟪x, ξ x⟫_ℝ) := by
      rw [radialGrad, frob_smul_left, frob_sub_left, frob_smul_left, frob_outer_left]
    simp only [coeff, frob_weight_radialGrad a c γ hx, frob_weight_left a c x ξ, h1]
    ring

/-! ## The weak equation -/

/-- **The weak equation of the family.** Let `n ≥ 2`, `γ ≠ 0`, `γ < n`, and let `a`, `c`, `γ`
satisfy the characteristic equation `γ (γ - n) + κ μ = 0`, `κ = a n + c - (a + c) γ`,
`μ = c (n - 1) - (a + c) γ`. Then `∫_Ω A(x)(∇u, ∇φ) dx = 0` for `u(x) = x |x|^(-γ)` and every
smooth `φ` with compact support in an open set `Ω`, whether or not `Ω` contains the origin.
The proof multiplies by `γ`, replaces `A ∇u` by its combination of `∇u` and `|x|^(-γ) I`, and
turns `∫ ∇u : ∇φ` into `(n - γ) ∫ |x|^(-γ) div φ`; what is left is the characteristic number
times `∫ |x|^(-γ) div φ`. -/
theorem integral_coeff_radialGrad_eq_zero (hn : 2 ≤ n) (hγ0 : γ ≠ 0) (hγ : γ < n)
    (hchar : γ * (γ - n) + (a * n + c - (a + c) * γ) * (c * (n - 1) - (a + c) * γ) = 0)
    {Ω : Set (ℝ^n)} (hΩ : IsOpen Ω) {φ : ℝ^n → ℝ^n} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
    ∫ x in Ω, coeff a c x (radialGrad γ x) (fderiv ℝ φ x) = 0 := by
  have hW := hasWeakGradient_radial hn hγ hΩ
  -- the two integrands that remain are integrable
  have hI1 : IntegrableOn (fun x ↦ frob (radialGrad γ x) (fderiv ℝ φ x)) Ω :=
    integrableOn_frob_fderiv hW.locallyIntegrable_gradient hφ hc hs
  have hI2 : IntegrableOn (fun x ↦ ‖x‖ ^ (-γ) *
      frob (ContinuousLinearMap.id ℝ (ℝ^n)) (fderiv ℝ φ x)) Ω :=
    integrableOn_mul_div ((locallyIntegrable_norm_rpow_neg (by omega) hγ).locallyIntegrableOn Ω)
      hφ hc hs
  -- `∫ ∇u : ∇φ = (n - γ) ∫ |x|^(-γ) div φ`
  have htr : ∀ x : ℝ^n, frob (ContinuousLinearMap.id ℝ (ℝ^n)) (radialGrad γ x) *
      frob (ContinuousLinearMap.id ℝ (ℝ^n)) (fderiv ℝ φ x) =
      (n - γ) * (‖x‖ ^ (-γ) * frob (ContinuousLinearMap.id ℝ (ℝ^n)) (fderiv ℝ φ x)) := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · rw [radialGrad_zero hγ0, frob_zero_right, zero_mul, norm_zero,
        Real.zero_rpow (neg_ne_zero.mpr hγ0), zero_mul, mul_zero]
    · rw [frob_id_radialGrad γ hx]
      ring
  have hNL := hW.integral_frob_eq (fun x i j ↦ radialGrad_symm γ x i j) hφ hc hs
  simp only [htr] at hNL
  rw [integral_const_mul] at hNL
  -- multiply the equation by `γ` and use the pointwise identity
  have key : γ * ∫ x in Ω, coeff a c x (radialGrad γ x) (fderiv ℝ φ x) = 0 := by
    rw [← integral_const_mul]
    simp only [coeff_radialGrad hγ0]
    rw [integral_add (hI1.const_mul _) (hI2.const_mul _), integral_const_mul,
      integral_const_mul, hNL]
    have hnum : (γ - (a * n + c - (a + c) * γ) * c) * (n - γ) +
        (a * n + c - (a + c) * γ) * (a * γ + c) = 0 := by
      linear_combination (-1 : ℝ) * hchar
    calc _ = ((γ - (a * n + c - (a + c) * γ) * c) * (n - γ) +
          (a * n + c - (a + c) * γ) * (a * γ + c)) *
          ∫ x in Ω, ‖x‖ ^ (-γ) * frob (ContinuousLinearMap.id ℝ (ℝ^n)) (fderiv ℝ φ x) := by
          ring
      _ = 0 := by rw [hnum, zero_mul]
  exact (mul_eq_zero.mp key).resolve_left hγ0

/-- **A weak solution in `W^{1,2}` for every member of the family.** Let `n ≥ 2`, `γ ≠ 0`,
`2γ < n`, and let `a`, `c`, `γ` satisfy the characteristic equation. On every bounded open set
`Ω` the map `u(x) = x |x|^(-γ)` is in `W^{1,2}` with gradient `|x|^(-γ) (I - γ x ⊗ x / |x|²)` and
is a weak solution of the system with coefficients `coeff a c`. De Giorgi's example is the member
`a = n - 2`, `c = n`, and that of Giusti and Miranda the member `a = 1`, `c = 2 / (n - 2)`,
`γ = 1`. -/
theorem isWeakSolution_radial (hn : 2 ≤ n) (hγ0 : γ ≠ 0) (hγ : 2 * γ < n)
    (hchar : γ * (γ - n) + (a * n + c - (a + c) * γ) * (c * (n - 1) - (a + c) * γ) = 0)
    {Ω : Set (ℝ^n)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) :
    IsWeakSolution Ω (coeff a c) (radial γ) (radialGrad γ) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hγn : γ < n := by linarith
  exact
    { weakGradient := hasWeakGradient_radial hn hγn hΩ
      memLp := memLp_radial (by omega) (by linarith) hb
      memLp_gradient := memLp_radialGrad (by omega) hγ hb
      integrable := fun φ hφ hc _ ↦ (legendre_coeff a c).integrable
        (memLp_radialGrad (by omega) hγ hb) (memLp_fderiv_of_hasCompactSupport hφ hc _)
      equation := fun φ hφ hc hs ↦
        integral_coeff_radialGrad_eq_zero hn hγ0 hγn hchar hΩ hφ hc hs }

/-- **The members of the family minimize their energy.** Under the hypotheses of
`isWeakSolution_radial`, `u(x) = x |x|^(-γ)` minimizes `∫ |∇v|² + (b : ∇v)²` on `Ω` and on every
open subset `U`, among the maps `u + ψ` with `ψ ∈ W₀^{1,2}(U)`: the functional is convex, so a
weak solution of its Euler–Lagrange system is a minimizer
(`Elliptic.IsWeakSolution.isMinimizer`). -/
theorem isMinimizer_radial (hn : 2 ≤ n) (hγ0 : γ ≠ 0) (hγ : 2 * γ < n)
    (hchar : γ * (γ - n) + (a * n + c - (a + c) * γ) * (c * (n - 1) - (a + c) * γ) = 0)
    {Ω : Set (ℝ^n)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) :
    IsMinimizer Ω (coeff a c) (radialGrad γ) :=
  (isWeakSolution_radial hn hγ0 hγ hchar hΩ hb).isMinimizer (legendre_coeff a c) zero_le_one
    (coeff_symm a c)

/-- **The family of discontinuous solutions.** Let `n ≥ 2`, `1 ≤ γ`, `2γ < n`, and let `a`, `c`,
`γ` satisfy the characteristic equation `γ (γ - n) + κ μ = 0`. Then on every bounded open set `Ω`
of `ℝⁿ`: the coefficients `coeff a c` are bilinear, measurable, elliptic with constant `1`,
bounded and symmetric; the map `u(x) = x |x|^(-γ)` is in `W^{1,2}`, is a weak solution of the
system and minimizes its energy; and no function that agrees with `u` almost everywhere on a
ball around the origin is continuous at the origin. The hypotheses force `n ≥ 3`.

These are the conditions (3.14), (3.15) and (3.16) of Podio Guidugli (1977), which he sums up in
(3.17). De Giorgi's example
(`γ > 1`, unbounded) and the frozen coefficients of Giusti and Miranda (`γ = 1`, bounded) are
members. The statement collects `legendre_coeff`, `coeff_symm`, `isWeakSolution_radial`,
`isMinimizer_radial` and `not_continuousAt_radial`. -/
theorem counterexample_radial (hn : 2 ≤ n) (hγ1 : 1 ≤ γ) (hγ : 2 * γ < n)
    (hchar : γ * (γ - n) + (a * n + c - (a + c) * γ) * (c * (n - 1) - (a + c) * γ) = 0)
    {Ω : Set (ℝ^n)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) :
    Legendre (coeff (n := n) a c) 1 (1 + (a ^ 2 * n + max (2 * a * c + c ^ 2) 0)) ∧
      (∀ (x : ℝ^n) (ξ η : ℝ^n →L[ℝ] ℝ^n), coeff a c x ξ η = coeff a c x η ξ) ∧
      IsWeakSolution Ω (coeff a c) (radial γ) (radialGrad γ) ∧
      IsMinimizer Ω (coeff a c) (radialGrad γ) ∧
      ∀ (v : ℝ^n → ℝ^n) (ε : ℝ), 0 < ε → v =ᵐ[volume.restrict (ball 0 ε)] radial γ →
        ¬ContinuousAt v 0 :=
  have hγ0 : γ ≠ 0 := (zero_lt_one.trans_le hγ1).ne'
  ⟨legendre_coeff a c, coeff_symm a c, isWeakSolution_radial hn hγ0 hγ hchar hΩ hb,
    isMinimizer_radial hn hγ0 hγ hchar hΩ hb,
    fun _ _ hε hv ↦ not_continuousAt_radial (by omega) hγ1 hε hv⟩

end Elliptic
