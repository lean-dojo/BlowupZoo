/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.GradientAngularGram
public import NavierStokes.Nonuniqueness.Exact.OddFields.AngularGram
public import Upstream.PDEAtlas.CoordinateSystems.Spherical.QuadrantPairings

/-!
# The tangential Gram numbers of the gradient of a stored odd field

## Motivation

At a node in `β` the tangential entries `(θ, θ)` and `(φ, φ)` of the gradient of the later
part of a stored odd field are combinations over the columns, `∑ b_l T_l' + a_l S_l` and
`∑ a_l S_l + b_l cos θ Q_l`, for the gradient bounds of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 43-44). What is the integral over `[0, π/2]`, for the
weight `sin θ`, of the sum of the products of these two entries for two rows `(a, b)` and
`(a', b')`?

## The idea

With `D = ∑ b_l T_l'`, `U = ∑ a_l S_l`, `Q = ∑ b_l Q_l`, `T = ∑ b_l T_l` and
`E = ∑ b_l μ_l S_l`, the Legendre equation gives `cos θ Q + D = E` and `T = sin θ Q`. So
`(D + U)(D' + U') + (U + cos θ Q)(U' + cos θ Q')` is
`(D D' + cos θ Q · cos θ Q') + 2 U U' + U E' + E U'`. The first bracket integrates to
`∫ E E' sin θ - ∫ T T' sin θ` by one integration by parts, and each of the five pairings is a
pairing of two combinations of one orthogonal basis, so it is a single sum over the columns
with the Gram numbers `1/(4l+3)` and `μ_l/(4l+3)`.

## Main results

* `integral_deriv_polar_mul_deriv_polar_add_mul_sin` (scope: all `L`, all pairs of columns):
  `∫₀^{π/2} (T_l' T_k' + cos θ Q_l · cos θ Q_k) sin θ` is `(μ_l² - μ_l)/(4l+3)` for `l = k` and
  zero otherwise.
* `integral_scalar_mul_deriv_polar_add_mul_sin` (all `L`, all pairs of columns):
  `∫₀^{π/2} S_l (T_k' + cos θ Q_k) sin θ` is `μ_l/(4l+3)` for `l = k` and zero otherwise.
* `integral_tangential_form_mul_sin` (all `L`, all coefficients `a`, `b`, `a'`, `b'`):
  `∫₀^{π/2} ((D + U)(D' + U') + (U + cos θ Q)(U' + cos θ Q')) sin θ` is
  `∑_l (2 a_l a'_l + μ_l (a_l b'_l + b_l a'_l) + (μ_l² - μ_l) b_l b'_l) / (4l+3)`.

## Relations

Uses `PDE.CoordinateSystems.Spherical.intervalIntegral_tangential_pairing` and
`PDE.Analysis.integral_sum_mul_sum_mul_eq_sum_sum`
(`Upstream/PDEAtlas/CoordinateSystems/Spherical/QuadrantPairings.lean`),
`cos_mul_polarOverSin_add_deriv`, `polarAngularBasis_eq_sin_mul` and the continuity lemmas of
`Exact/OddFields/GradientAngularGram.lean`, and `integral_scalar_mul_scalar_mul_sin`,
`integral_polar_mul_polar_mul_sin` (`Exact/OddFields/AngularGram.lean`). The statement has the
four combinations as separate sums; a bracket `∑ (b_l T_l' + a_l S_l)` is brought to this form
by `Finset.sum_add_distrib`, and `∑ b_l (cos θ Q_l)` by `Finset.mul_sum`.

## What stays open

The swirl numbers and the forms under the sine rule are not in this module. The two Gram
numbers for single columns are proved on their own and are not derived from the form.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.Eigenpair

open Finset
open PDE.CoordinateSystems.Spherical (intervalIntegral_tangential_pairing)

/-! ### The tangential Gram numbers of two columns -/

/-- **The Gram numbers of the tangential parts of the meridional gradient.** For every `L` and
all columns `l`, `k`, `∫₀^{π/2} (T_l' T_k' + cos θ Q_l · cos θ Q_k) sin θ dθ` is
`(μ_l² - μ_l)/(4l+3)` for `l = k` and zero otherwise, with `μ_l = (2l+1)(2l+2)` and
`Q = polarOverSin`. By `intervalIntegral_tangential_pairing` the integral is
`μ_l μ_k ∫ S_l S_k sin θ - ∫ T_l T_k sin θ`, and the two Gram numbers are those of
`AngularGram.lean`. -/
theorem integral_deriv_polar_mul_deriv_polar_add_mul_sin {L : ℕ} (l k : Fin L) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (deriv (polarAngularBasis L l) θ * deriv (polarAngularBasis L k) θ +
          Real.cos θ * polarOverSin L l θ * (Real.cos θ * polarOverSin L k θ)) * Real.sin θ =
      if (l : ℕ) = k then
        (angularEigenvalue l ^ 2 - angularEigenvalue l) / (4 * (l : ℝ) + 3) else 0 := by
  have h : ∫ θ in (0 : ℝ)..(Real.pi / 2),
      (deriv (polarAngularBasis L l) θ * deriv (polarAngularBasis L k) θ +
        Real.cos θ * polarOverSin L l θ * (Real.cos θ * polarOverSin L k θ)) * Real.sin θ =
      (∫ θ in (0 : ℝ)..(Real.pi / 2), angularEigenvalue l * scalarAngularBasis L l θ *
        (angularEigenvalue k * scalarAngularBasis L k θ) * Real.sin θ) -
        ∫ θ in (0 : ℝ)..(Real.pi / 2),
          polarAngularBasis L l θ * polarAngularBasis L k θ * Real.sin θ :=
    intervalIntegral_tangential_pairing
      (E₁ := fun θ ↦ angularEigenvalue l * scalarAngularBasis L l θ)
      (E₂ := fun θ ↦ angularEigenvalue k * scalarAngularBasis L k θ)
      (fun θ ↦ (hasDerivAt_polarAngularBasis L l θ).differentiableAt.hasDerivAt)
      (fun θ ↦ (hasDerivAt_polarAngularBasis L k θ).differentiableAt.hasDerivAt)
      (polarAngularBasis_eq_sin_mul L l) (polarAngularBasis_eq_sin_mul L k)
      (cos_mul_polarOverSin_add_deriv L l) (cos_mul_polarOverSin_add_deriv L k)
      (continuous_deriv_polarAngularBasis L l) (continuous_deriv_polarAngularBasis L k)
      (continuous_const.mul (continuous_scalarAngularBasis L l))
      (continuous_const.mul (continuous_scalarAngularBasis L k))
  have hS : ∫ θ in (0 : ℝ)..(Real.pi / 2), angularEigenvalue l * scalarAngularBasis L l θ *
        (angularEigenvalue k * scalarAngularBasis L k θ) * Real.sin θ =
      angularEigenvalue l * angularEigenvalue k * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        scalarAngularBasis L l θ * scalarAngularBasis L k θ * Real.sin θ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ ↦ by ring
  rw [h, hS, integral_scalar_mul_scalar_mul_sin, integral_polar_mul_polar_mul_sin]
  by_cases hlk : (l : ℕ) = k
  · obtain rfl : l = k := Fin.ext hlk
    rw [ite_eq_left hlk, ite_eq_left hlk, ite_eq_left hlk, angularEigenvalue]
    ring
  · rw [ite_eq_right hlk, ite_eq_right hlk, ite_eq_right hlk]
    ring

/-- **The Gram numbers of the scalar basis against the tangential parts.** For every `L` and
all columns `l`, `k`, `∫₀^{π/2} S_l (T_k' + cos θ Q_k) sin θ dθ` is `μ_l/(4l+3)` for `l = k`
and zero otherwise: the bracket is `μ_k S_k` (`cos_mul_polarOverSin_add_deriv`), and the Gram
numbers of the scalar basis are `integral_scalar_mul_scalar_mul_sin`. -/
theorem integral_scalar_mul_deriv_polar_add_mul_sin {L : ℕ} (l k : Fin L) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), scalarAngularBasis L l θ *
        (deriv (polarAngularBasis L k) θ + Real.cos θ * polarOverSin L k θ) * Real.sin θ =
      if (l : ℕ) = k then angularEigenvalue l / (4 * (l : ℝ) + 3) else 0 := by
  have h : ∫ θ in (0 : ℝ)..(Real.pi / 2), scalarAngularBasis L l θ *
        (deriv (polarAngularBasis L k) θ + Real.cos θ * polarOverSin L k θ) * Real.sin θ =
      angularEigenvalue k * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        scalarAngularBasis L l θ * scalarAngularBasis L k θ * Real.sin θ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ ↦ by
      linear_combination (scalarAngularBasis L l θ * Real.sin θ) *
        cos_mul_polarOverSin_add_deriv L k θ
  rw [h, integral_scalar_mul_scalar_mul_sin]
  by_cases hlk : (l : ℕ) = k
  · obtain rfl : l = k := Fin.ext hlk
    rw [ite_eq_left hlk, ite_eq_left hlk]
    ring
  · rw [ite_eq_right hlk, ite_eq_right hlk, mul_zero]

/-! ### Combinations of the columns -/

/-- The combination `∑ c_l S_l` of the scalar basis. -/
private def sComb {L : ℕ} (c : Fin L → ℝ) (θ : ℝ) : ℝ :=
  ∑ l : Fin L, c l * scalarAngularBasis L l θ

/-- The combination `∑ c_l T_l` of the polar basis. -/
private def pComb {L : ℕ} (c : Fin L → ℝ) (θ : ℝ) : ℝ :=
  ∑ l : Fin L, c l * polarAngularBasis L l θ

/-- The combination `∑ c_l T_l'` of the derivatives of the polar basis. -/
private def dComb {L : ℕ} (c : Fin L → ℝ) (θ : ℝ) : ℝ :=
  ∑ l : Fin L, c l * deriv (polarAngularBasis L l) θ

/-- The combination `∑ c_l Q_l` of the regular quotients of the polar basis. -/
private def qComb {L : ℕ} (c : Fin L → ℝ) (θ : ℝ) : ℝ :=
  ∑ l : Fin L, c l * polarOverSin L l θ

/-- A combination of the scalar basis is continuous. -/
private theorem continuous_sComb {L : ℕ} (c : Fin L → ℝ) : Continuous (sComb c) := by
  have h : Continuous fun θ ↦ ∑ l : Fin L, c l * scalarAngularBasis L l θ :=
    continuous_finsetSum _ fun l _ ↦ continuous_const.mul (continuous_scalarAngularBasis L l)
  exact h

/-- A combination of the derivatives of the polar basis is continuous. -/
private theorem continuous_dComb {L : ℕ} (c : Fin L → ℝ) : Continuous (dComb c) := by
  have h : Continuous fun θ ↦ ∑ l : Fin L, c l * deriv (polarAngularBasis L l) θ :=
    continuous_finsetSum _ fun l _ ↦
      continuous_const.mul (continuous_deriv_polarAngularBasis L l)
  exact h

/-- A combination of the regular quotients is continuous. -/
private theorem continuous_qComb {L : ℕ} (c : Fin L → ℝ) : Continuous (qComb c) := by
  have h : Continuous fun θ ↦ ∑ l : Fin L, c l * polarOverSin L l θ :=
    continuous_finsetSum _ fun l _ ↦ continuous_const.mul (continuous_polarOverSin L l)
  exact h

/-- A combination of the polar basis has the combination of the derivatives as derivative. -/
private theorem hasDerivAt_pComb {L : ℕ} (c : Fin L → ℝ) (θ : ℝ) :
    HasDerivAt (pComb c) (dComb c θ) θ := by
  have h : HasDerivAt (fun t ↦ ∑ l : Fin L, c l * polarAngularBasis L l t)
      (∑ l : Fin L, c l * deriv (polarAngularBasis L l) θ) θ :=
    HasDerivAt.fun_sum fun l _ ↦
      ((hasDerivAt_polarAngularBasis L l θ).differentiableAt.hasDerivAt).const_mul (c l)
  exact h

/-- A combination of the polar basis is `sin θ` times the combination of the quotients. -/
private theorem pComb_eq_sin_mul {L : ℕ} (c : Fin L → ℝ) (θ : ℝ) :
    pComb c θ = Real.sin θ * qComb c θ := by
  have h : ∑ l : Fin L, c l * polarAngularBasis L l θ =
      Real.sin θ * ∑ l : Fin L, c l * polarOverSin L l θ := by
    rw [mul_sum]
    exact sum_congr rfl fun l _ ↦ by
      linear_combination c l * polarAngularBasis_eq_sin_mul L l θ
  exact h

/-- The Legendre equation for a combination: `cos θ ∑ c_l Q_l + ∑ c_l T_l' = ∑ c_l μ_l S_l`. -/
private theorem cos_mul_qComb_add_dComb {L : ℕ} (c : Fin L → ℝ) (θ : ℝ) :
    Real.cos θ * qComb c θ + dComb c θ = sComb (fun l ↦ c l * angularEigenvalue l) θ := by
  have h : Real.cos θ * (∑ l : Fin L, c l * polarOverSin L l θ) +
      ∑ l : Fin L, c l * deriv (polarAngularBasis L l) θ =
      ∑ l : Fin L, c l * angularEigenvalue l * scalarAngularBasis L l θ := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun l _ ↦ by
      linear_combination c l * cos_mul_polarOverSin_add_deriv L l θ
  exact h

/-! ### The pairings of two combinations of one basis -/

/-- A double sum against a diagonal matrix is a single sum. -/
private theorem sum_sum_mul_mul_ite_val {L : ℕ} (x y N : Fin L → ℝ) :
    ∑ l : Fin L, ∑ k : Fin L, x l * y k * (if (l : ℕ) = k then N l else 0) =
      ∑ l : Fin L, x l * y l * N l := by
  refine sum_congr rfl fun l _ ↦ ?_
  rw [sum_eq_single l]
  · rw [ite_eq_left (rfl : (l : ℕ) = l)]
  · intro k _ hkl
    rw [ite_eq_right (fun h : (l : ℕ) = k ↦ hkl (Fin.ext h.symm)), mul_zero]
  · intro h
    exact absurd (mem_univ l) h

/-- The pairing of two combinations of the scalar basis on `[0, π/2]`:
`∫ (∑ x_l S_l)(∑ y_k S_k) sin θ = ∑ x_l y_l / (4l+3)`. -/
private theorem integral_sComb_mul_sComb {L : ℕ} (x y : Fin L → ℝ) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), sComb x θ * sComb y θ * Real.sin θ =
      ∑ l : Fin L, x l * y l * (1 / (4 * (l : ℝ) + 3)) := by
  have h : ∫ θ in (0 : ℝ)..(Real.pi / 2), (∑ l : Fin L, x l * scalarAngularBasis L l θ) *
        (∑ k : Fin L, y k * scalarAngularBasis L k θ) * Real.sin θ =
      ∑ l : Fin L, ∑ k : Fin L, x l * y k * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        scalarAngularBasis L l θ * scalarAngularBasis L k θ * Real.sin θ :=
    PDE.Analysis.integral_sum_mul_sum_mul_eq_sum_sum (continuous_scalarAngularBasis L)
      (continuous_scalarAngularBasis L) Real.continuous_sin x y
  simp only [integral_scalar_mul_scalar_mul_sin] at h
  exact h.trans (sum_sum_mul_mul_ite_val x y fun l ↦ 1 / (4 * (l : ℝ) + 3))

/-- The pairing of two combinations of the polar basis on `[0, π/2]`:
`∫ (∑ x_l T_l)(∑ y_k T_k) sin θ = ∑ x_l y_l (2l+1)(2l+2) / (4l+3)`. -/
private theorem integral_pComb_mul_pComb {L : ℕ} (x y : Fin L → ℝ) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), pComb x θ * pComb y θ * Real.sin θ =
      ∑ l : Fin L, x l * y l * ((2 * (l : ℝ) + 1) * (2 * l + 2) / (4 * l + 3)) := by
  have h : ∫ θ in (0 : ℝ)..(Real.pi / 2), (∑ l : Fin L, x l * polarAngularBasis L l θ) *
        (∑ k : Fin L, y k * polarAngularBasis L k θ) * Real.sin θ =
      ∑ l : Fin L, ∑ k : Fin L, x l * y k * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        polarAngularBasis L l θ * polarAngularBasis L k θ * Real.sin θ :=
    PDE.Analysis.integral_sum_mul_sum_mul_eq_sum_sum (continuous_polarAngularBasis L)
      (continuous_polarAngularBasis L) Real.continuous_sin x y
  simp only [integral_polar_mul_polar_mul_sin] at h
  exact h.trans (sum_sum_mul_mul_ite_val x y
    fun l ↦ (2 * (l : ℝ) + 1) * (2 * l + 2) / (4 * l + 3))

/-! ### The tangential form -/

/-- **The tangential Gram form of two rows.** For every `L` and all coefficients `a`, `b`,
`a'`, `b'`, with `D = ∑ b_l T_l'`, `U = ∑ a_l S_l`, `Q = ∑ b_l Q_l` and the same with primes,
`∫₀^{π/2} ((D + U)(D' + U') + (U + cos θ Q)(U' + cos θ Q')) sin θ dθ` is
`∑_l (2 a_l a'_l + μ_l (a_l b'_l + b_l a'_l) + (μ_l² - μ_l) b_l b'_l) / (4l+3)`. By the
Legendre equation the integrand is `(D D' + cos θ Q · cos θ Q') + 2 U U' + U E' + E U'` with
`E = ∑ b_l μ_l S_l`; the first bracket is `intervalIntegral_tangential_pairing`, and the
pairings of two combinations of one basis are single sums. -/
theorem integral_tangential_form_mul_sin {L : ℕ} (a b a' b' : Fin L → ℝ) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (((∑ l : Fin L, b l * deriv (polarAngularBasis L l) θ) +
              ∑ l : Fin L, a l * scalarAngularBasis L l θ) *
            ((∑ k : Fin L, b' k * deriv (polarAngularBasis L k) θ) +
              ∑ k : Fin L, a' k * scalarAngularBasis L k θ) +
          ((∑ l : Fin L, a l * scalarAngularBasis L l θ) +
              Real.cos θ * ∑ l : Fin L, b l * polarOverSin L l θ) *
            ((∑ k : Fin L, a' k * scalarAngularBasis L k θ) +
              Real.cos θ * ∑ k : Fin L, b' k * polarOverSin L k θ)) * Real.sin θ =
      ∑ l : Fin L, (2 * (a l * a' l) + angularEigenvalue l * (a l * b' l + b l * a' l) +
        (angularEigenvalue l ^ 2 - angularEigenvalue l) * (b l * b' l)) / (4 * (l : ℝ) + 3) := by
  change ∫ θ in (0 : ℝ)..(Real.pi / 2),
      ((dComb b θ + sComb a θ) * (dComb b' θ + sComb a' θ) +
        (sComb a θ + Real.cos θ * qComb b θ) * (sComb a' θ + Real.cos θ * qComb b' θ)) *
          Real.sin θ = _
  have hpar : ∫ θ in (0 : ℝ)..(Real.pi / 2),
      (dComb b θ * dComb b' θ + Real.cos θ * qComb b θ * (Real.cos θ * qComb b' θ)) *
        Real.sin θ =
      (∫ θ in (0 : ℝ)..(Real.pi / 2), sComb (fun l ↦ b l * angularEigenvalue l) θ *
        sComb (fun l ↦ b' l * angularEigenvalue l) θ * Real.sin θ) -
        ∫ θ in (0 : ℝ)..(Real.pi / 2), pComb b θ * pComb b' θ * Real.sin θ :=
    intervalIntegral_tangential_pairing (hasDerivAt_pComb b) (hasDerivAt_pComb b')
      (pComb_eq_sin_mul b) (pComb_eq_sin_mul b') (cos_mul_qComb_add_dComb b)
      (cos_mul_qComb_add_dComb b') (continuous_dComb b) (continuous_dComb b')
      (continuous_sComb _) (continuous_sComb _)
  have hEE : ∫ θ in (0 : ℝ)..(Real.pi / 2), sComb (fun l ↦ b l * angularEigenvalue l) θ *
        sComb (fun l ↦ b' l * angularEigenvalue l) θ * Real.sin θ =
      ∑ l : Fin L, b l * angularEigenvalue l * (b' l * angularEigenvalue l) *
        (1 / (4 * (l : ℝ) + 3)) :=
    integral_sComb_mul_sComb (fun l ↦ b l * angularEigenvalue l)
      fun l ↦ b' l * angularEigenvalue l
  have hTT := integral_pComb_mul_pComb b b'
  have hUU := integral_sComb_mul_sComb a a'
  have hUE : ∫ θ in (0 : ℝ)..(Real.pi / 2),
      sComb a θ * sComb (fun l ↦ b' l * angularEigenvalue l) θ * Real.sin θ =
      ∑ l : Fin L, a l * (b' l * angularEigenvalue l) * (1 / (4 * (l : ℝ) + 3)) :=
    integral_sComb_mul_sComb a fun l ↦ b' l * angularEigenvalue l
  have hEU : ∫ θ in (0 : ℝ)..(Real.pi / 2),
      sComb (fun l ↦ b l * angularEigenvalue l) θ * sComb a' θ * Real.sin θ =
      ∑ l : Fin L, b l * angularEigenvalue l * a' l * (1 / (4 * (l : ℝ) + 3)) :=
    integral_sComb_mul_sComb (fun l ↦ b l * angularEigenvalue l) a'
  -- the continuity of the four integrands
  have hcA : Continuous fun θ ↦
      (dComb b θ * dComb b' θ + Real.cos θ * qComb b θ * (Real.cos θ * qComb b' θ)) *
        Real.sin θ :=
    (((continuous_dComb b).mul (continuous_dComb b')).add
      ((Real.continuous_cos.mul (continuous_qComb b)).mul
        (Real.continuous_cos.mul (continuous_qComb b')))).mul Real.continuous_sin
  have hcB : Continuous fun θ ↦ sComb a θ * sComb a' θ * Real.sin θ :=
    ((continuous_sComb a).mul (continuous_sComb a')).mul Real.continuous_sin
  have hcC : Continuous fun θ ↦
      sComb a θ * sComb (fun l ↦ b' l * angularEigenvalue l) θ * Real.sin θ :=
    ((continuous_sComb a).mul (continuous_sComb _)).mul Real.continuous_sin
  have hcD : Continuous fun θ ↦
      sComb (fun l ↦ b l * angularEigenvalue l) θ * sComb a' θ * Real.sin θ :=
    ((continuous_sComb _).mul (continuous_sComb a')).mul Real.continuous_sin
  -- the integrand through the Legendre equation, and the integral of the sum
  have hG : ∫ θ in (0 : ℝ)..(Real.pi / 2),
      ((dComb b θ + sComb a θ) * (dComb b' θ + sComb a' θ) +
        (sComb a θ + Real.cos θ * qComb b θ) * (sComb a' θ + Real.cos θ * qComb b' θ)) *
          Real.sin θ =
      ∫ θ in (0 : ℝ)..(Real.pi / 2),
        ((dComb b θ * dComb b' θ + Real.cos θ * qComb b θ * (Real.cos θ * qComb b' θ)) *
            Real.sin θ +
          (2 * (sComb a θ * sComb a' θ * Real.sin θ) +
            sComb a θ * sComb (fun l ↦ b' l * angularEigenvalue l) θ * Real.sin θ +
            sComb (fun l ↦ b l * angularEigenvalue l) θ * sComb a' θ * Real.sin θ)) :=
    intervalIntegral.integral_congr fun θ _ ↦ by
      linear_combination (sComb a' θ * Real.sin θ) * cos_mul_qComb_add_dComb b θ +
        (sComb a θ * Real.sin θ) * cos_mul_qComb_add_dComb b' θ
  have h1 : ∫ θ in (0 : ℝ)..(Real.pi / 2),
      ((dComb b θ * dComb b' θ + Real.cos θ * qComb b θ * (Real.cos θ * qComb b' θ)) *
          Real.sin θ +
        (2 * (sComb a θ * sComb a' θ * Real.sin θ) +
          sComb a θ * sComb (fun l ↦ b' l * angularEigenvalue l) θ * Real.sin θ +
          sComb (fun l ↦ b l * angularEigenvalue l) θ * sComb a' θ * Real.sin θ)) =
      (∫ θ in (0 : ℝ)..(Real.pi / 2),
        (dComb b θ * dComb b' θ + Real.cos θ * qComb b θ * (Real.cos θ * qComb b' θ)) *
          Real.sin θ) +
        ∫ θ in (0 : ℝ)..(Real.pi / 2),
          (2 * (sComb a θ * sComb a' θ * Real.sin θ) +
            sComb a θ * sComb (fun l ↦ b' l * angularEigenvalue l) θ * Real.sin θ +
            sComb (fun l ↦ b l * angularEigenvalue l) θ * sComb a' θ * Real.sin θ) :=
    intervalIntegral.integral_add (hcA.intervalIntegrable _ _)
      ((((continuous_const.mul hcB).add hcC).add hcD).intervalIntegrable _ _)
  have h2 : ∫ θ in (0 : ℝ)..(Real.pi / 2),
      (2 * (sComb a θ * sComb a' θ * Real.sin θ) +
        sComb a θ * sComb (fun l ↦ b' l * angularEigenvalue l) θ * Real.sin θ +
        sComb (fun l ↦ b l * angularEigenvalue l) θ * sComb a' θ * Real.sin θ) =
      (∫ θ in (0 : ℝ)..(Real.pi / 2),
        (2 * (sComb a θ * sComb a' θ * Real.sin θ) +
          sComb a θ * sComb (fun l ↦ b' l * angularEigenvalue l) θ * Real.sin θ)) +
        ∫ θ in (0 : ℝ)..(Real.pi / 2),
          sComb (fun l ↦ b l * angularEigenvalue l) θ * sComb a' θ * Real.sin θ :=
    intervalIntegral.integral_add
      (((continuous_const.mul hcB).add hcC).intervalIntegrable _ _)
      (hcD.intervalIntegrable _ _)
  have h3 : ∫ θ in (0 : ℝ)..(Real.pi / 2),
      (2 * (sComb a θ * sComb a' θ * Real.sin θ) +
        sComb a θ * sComb (fun l ↦ b' l * angularEigenvalue l) θ * Real.sin θ) =
      (∫ θ in (0 : ℝ)..(Real.pi / 2), 2 * (sComb a θ * sComb a' θ * Real.sin θ)) +
        ∫ θ in (0 : ℝ)..(Real.pi / 2),
          sComb a θ * sComb (fun l ↦ b' l * angularEigenvalue l) θ * Real.sin θ :=
    intervalIntegral.integral_add ((continuous_const.mul hcB).intervalIntegrable _ _)
      (hcC.intervalIntegrable _ _)
  have h4 : ∫ θ in (0 : ℝ)..(Real.pi / 2), 2 * (sComb a θ * sComb a' θ * Real.sin θ) =
      2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), sComb a θ * sComb a' θ * Real.sin θ :=
    intervalIntegral.integral_const_mul 2 _
  -- the five single sums as one
  have hfin : ∑ l : Fin L, (2 * (a l * a' l) + angularEigenvalue l * (a l * b' l + b l * a' l) +
        (angularEigenvalue l ^ 2 - angularEigenvalue l) * (b l * b' l)) / (4 * (l : ℝ) + 3) =
      (∑ l : Fin L, b l * angularEigenvalue l * (b' l * angularEigenvalue l) *
          (1 / (4 * (l : ℝ) + 3))) -
        (∑ l : Fin L, b l * b' l * ((2 * (l : ℝ) + 1) * (2 * l + 2) / (4 * l + 3))) +
        2 * (∑ l : Fin L, a l * a' l * (1 / (4 * (l : ℝ) + 3))) +
        (∑ l : Fin L, a l * (b' l * angularEigenvalue l) * (1 / (4 * (l : ℝ) + 3))) +
        ∑ l : Fin L, b l * angularEigenvalue l * a' l * (1 / (4 * (l : ℝ) + 3)) := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun l _ ↦ by
      rw [angularEigenvalue]
      ring
  linear_combination hG + h1 + h2 + h3 + h4 + hpar + hEE - hTT + 2 * hUU + hUE + hEU - hfin

end NavierStokes.SpectralProfile.Eigenpair
