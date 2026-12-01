/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.ModeIntegrals
public import CAS.Continuum.Quadrature.Gaussian.HermiteRule
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Certified quadrature on the ball `B(0, 32)`

An axisymmetric integrand `F` on `B(0, R)` whose meridian profile
`r² ∫₀^π F (point r θ 0) sin θ dθ` agrees on `(0, R)` with a smooth function `f` has
`∫_{B(0,R)} F = 2π ∫₀ᴿ f`. The radial integral is certified by a valid `HermiteRule` with `n`
rational nodes on `P` equal panels: given bounds `M p ≥ |f⁽²ⁿ⁾|` and `L p ≥ |f'|` on the `p`th
panel and approximations `y p i` of `f` at the rational nodes with errors `e p i`, the ball
integral lies in `[2π (c - ε), 2π (c + ε)]` with the rule value `c = ballQuadratureValue` and the
error budget `ε = ballQuadratureError` (`integral_ball_mem`).

The integrands of the ball spectral problem are of this form: the mass pairing of two basis
functions (`massRadialFunction`) and their pairing through the compensation matrix
(`compensationRadialFunction`), both finite combinations of spherical Bessel functions, powers and
trigonometric modes (`integral_ball_inner_besselBasis_cartesianOperator_mem`).

## Implementation notes

Section 7.2 integrates in `(β, θ)` with the composite seven-point Newton–Cotes rule and an error
term in eighth derivatives. On the ball we integrate over the angles first, which leaves the radial
integral `2π ∫₀ᴿ f`, and certify it with a `HermiteRule` of `n` rational nodes per panel, whose
error term involves `f⁽²ⁿ⁾`.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3).
  Section 7.2: quadrature with error bounds for the integrals involving `Q`.
* P. J. Davis and P. Rabinowitz, *Methods of Numerical Integration*, 2nd ed., Academic Press,
  Orlando, 1984, [Zbl 0537.65020](https://zbmath.org/?q=an:0537.65020).
  Approximate integration over a finite interval, and error analysis.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open MeasureTheory Set Metric Real
open PDE.CoordinateSystems PDE.CoordinateSystems.Spherical PDE.Fluid.Stokes.Ball
open NavierStokes.SpectralProfile CAS.Continuum CAS.Continuum.HermiteRule
open scoped RealInnerProductSpace ContDiff

variable {n : ℕ}

/-- The value `∑ₚ h ∑ᵢ wᵢ yₚᵢ`, `h = R / (2P)`, of the composite rule on `[0, R]`. -/
def ballQuadratureValue (q : HermiteRule n) (R : ℝ) (P : ℕ) (y : ℕ → Fin n → ℝ) : ℝ :=
  ∑ p ∈ Finset.range P, R / P / 2 * ∑ i, (q.weight i : ℝ) * y p i

/-- The error budget of the composite rule on `[0, R]`: node values, slope terms and the
Hermite remainder, summed over the panels. -/
def ballQuadratureError (q : HermiteRule n) (R : ℝ) (P : ℕ) (M L : ℕ → ℝ)
    (e : ℕ → Fin n → ℝ) : ℝ :=
  ∑ p ∈ Finset.range P, (R / P / 2 * ∑ i, |(q.weight i : ℝ)| * e p i +
    ((R / P / 2) ^ 2 * L p * q.slopeMass +
      (R / P / 2) ^ (2 * n + 1) * (M p / (2 * n).factorial * q.nodalSquareIntegral)))

/-- Certified quadrature on a ball: an axisymmetric integrable `F` with smooth meridian profile
`f` has `∫_{B(0,R)} F ∈ [2π (c - ε), 2π (c + ε)]` for the composite rule value `c` and error
budget `ε` of `f` on `[0, R]`. -/
theorem integral_ball_mem (q : HermiteRule n) (hq : q.Valid) {P : ℕ} (hP : 0 < P)
    {F : ℝ^3 → ℝ} {R : ℝ} (hR : 0 < R) (hrot : IsInvariantUnderAxisRotation F)
    (hF : IntegrableOn F (ball 0 R)) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfF : ∀ r ∈ Ioo 0 R, r ^ 2 * ∫ θ in (0 : ℝ)..π, F (point r θ 0) * sin θ = f r)
    (M L : ℕ → ℝ)
    (hM : ∀ p < P, ∀ x ∈ Icc (panelPoint 0 R P p) (panelPoint 0 R P (p + 1)),
      |iteratedDeriv (2 * n) f x| ≤ M p)
    (hL : ∀ p < P, ∀ x ∈ Icc (panelPoint 0 R P p) (panelPoint 0 R P (p + 1)),
      |deriv f x| ≤ L p)
    (y e : ℕ → Fin n → ℝ) (hy : ∀ p < P, ∀ i, |f (q.panelNode 0 R P p i) - y p i| ≤ e p i) :
    ∫ x in ball (0 : ℝ^3) R, F x ∈
      Icc (2 * π * (ballQuadratureValue q R P y - ballQuadratureError q R P M L e))
        (2 * π * (ballQuadratureValue q R P y + ballQuadratureError q R P M L e)) := by
  rw [setIntegral_ball_eq_intervalIntegral hR.le hrot hF f hfF]
  have h := q.abs_integral_sub_composite_le hq hf hR hP M L hM hL y e hy
  simp only [sub_zero] at h
  have h' := abs_le.mp h
  have hpi : 0 ≤ 2 * π := by positivity
  constructor
  · exact mul_le_mul_of_nonneg_left (by unfold ballQuadratureValue ballQuadratureError; linarith)
      hpi
  · exact mul_le_mul_of_nonneg_left (by unfold ballQuadratureValue ballQuadratureError; linarith)
      hpi

/-- Certified quadrature for the pairing of two basis functions through the compensation
matrix on `B(0, 32)`. -/
theorem integral_ball_inner_besselBasis_cartesianOperator_mem {M L : ℕ}
    (Q : CompensationCoefficients M L) (q : HermiteRule n) (hq : q.Valid)
    {P : ℕ} (hP : 0 < P) {k k' : ModeKind} {l l' : ℕ} {α α' : ℝ}
    (h : BasisParameters k l α) (h' : BasisParameters k' l' α') (B D : ℕ → ℝ)
    (hB : ∀ p < P, ∀ x ∈ Icc (panelPoint 0 32 P p) (panelPoint 0 32 P (p + 1)),
      |iteratedDeriv (2 * n) (compensationRadialFunction Q k l α k' l' α') x| ≤ B p)
    (hD : ∀ p < P, ∀ x ∈ Icc (panelPoint 0 32 P p) (panelPoint 0 32 P (p + 1)),
      |deriv (compensationRadialFunction Q k l α k' l' α') x| ≤ D p)
    (y e : ℕ → Fin n → ℝ)
    (hy : ∀ p < P, ∀ i,
      |compensationRadialFunction Q k l α k' l' α' (q.panelNode 0 32 P p i) - y p i| ≤ e p i) :
    ∫ x in ball (0 : ℝ^3) 32, ⟪besselBasis 32 k l α x,
        Q.cartesianOperator x (besselBasis 32 k' l' α' x)⟫ ∈
      Icc (2 * π * (ballQuadratureValue q 32 P y - ballQuadratureError q 32 P B D e))
        (2 * π * (ballQuadratureValue q 32 P y + ballQuadratureError q 32 P B D e)) := by
  rw [integral_ball_inner_besselBasis_cartesianOperator_eq_radial Q h h']
  have hc := q.abs_integral_sub_composite_le hq
    (contDiff_compensationRadialFunction Q k l α k' l' α') (by norm_num : (0 : ℝ) < 32) hP B D
    hB hD y e hy
  simp only [sub_zero] at hc
  have h' := abs_le.mp hc
  have hpi : 0 ≤ 2 * π := by positivity
  constructor
  · exact mul_le_mul_of_nonneg_left (by unfold ballQuadratureValue ballQuadratureError; linarith)
      hpi
  · exact mul_le_mul_of_nonneg_left (by unfold ballQuadratureValue ballQuadratureError; linarith)
      hpi

/-! ### Pairings of combinations -/

/-- The pairing `⟪Q u, Q v⟫` of two continuous fields is integrable on every ball. -/
theorem integrableOn_inner_cartesianOperator_cartesianOperator {M L : ℕ}
    (Q : CompensationCoefficients M L) {u v : ℝ^3 → ℝ^3} (hu : Continuous u) (hv : Continuous v)
    (R : ℝ) :
    IntegrableOn (fun x ↦ ⟪Q.cartesianOperator x (u x), Q.cartesianOperator x (v x)⟫)
      (ball 0 R) := by
  obtain ⟨Cu, hCu⟩ := (isCompact_closedBall (0 : ℝ^3) R).exists_bound_of_continuousOn
    hu.continuousOn
  obtain ⟨Cv, hCv⟩ := (isCompact_closedBall (0 : ℝ^3) R).exists_bound_of_continuousOn
    hv.continuousOn
  have happly {w : ℝ^3 → ℝ^3} (hw : Continuous w) :
      Measurable fun x ↦ Q.cartesianOperator x (w x) :=
    isBoundedBilinearMap_apply.continuous.measurable.comp
      (Q.measurable_cartesianOperator.prodMk hw.measurable)
  have hbound {w : ℝ^3 → ℝ^3} {C : ℝ} (hC : ∀ x ∈ closedBall (0 : ℝ^3) R, ‖w x‖ ≤ C) (x : ℝ^3)
      (hx : x ∈ closedBall (0 : ℝ^3) R) : ‖Q.cartesianOperator x (w x)‖ ≤ Q.operatorBudget * C :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (Q.norm_cartesianOperator_le x)
      (hC x hx) (norm_nonneg _) Q.operatorBudget_nonneg)
  refine Measure.integrableOn_of_bounded
    (M := (Q.operatorBudget * Cu) * (Q.operatorBudget * Cv)) measure_ball_lt_top.ne
    (Measurable.inner (happly hu) (happly hv)).aestronglyMeasurable ?_
  refine (ae_restrict_mem measurableSet_ball).mono fun x hx ↦ ?_
  have hx' : x ∈ closedBall (0 : ℝ^3) R := ball_subset_closedBall hx
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hbound hCu x hx') (hbound hCv x hx')
    (norm_nonneg _) ((norm_nonneg _).trans (hbound hCu x hx')))

end NavierStokes.Nonuniqueness.Ball
