/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Analysis.Real.Sqrt

/-!
# Frozen numerical parameters of the Hou–Wang–Yang certificates

These rationals are the targets that one certificate proves and another consumes: the residual
bound of the stationary candidate, the shift of the compensation matrix, the ball capture
constants of both sectors, the finite-rank map norms, the radii of the profile correction and
the constants of the determinant criterion for the unstable eigenvalue. All are in Euclidean
volume on `ℝ³`. The file `Computation/Closure/frozen.json` lists the same values with their
float64 sources and is checked against this module by `Computation/Closure/freeze-parameters.py`.

The kernel-checked facts below are the exact arithmetic the assembly needs: the budget
`ε + (√g A + g I) r₀² ≤ a r₀` and `a r₀² ≤ 4 b r₁²` of the finite-rank correction theorem, the
coercivity constants `a ≤ 1/4 - η₁ - M₂ - K₇` and `b ≤ 1 - M₁` from the capture constants
`M₁ = K₅ + K₆ / (1 - ε₄²)` and `M₂ = η₂ M₁ + ε₃ p₀ / (1 - ε₃)`, the projection bounds
`p₀ ≥ μ_max g` of both sectors, the odd energy weight `(1 - θ) c ≤ 1/4 - η₁ - M₂`, and
positivity of `1 - θ - δ - ε t_G` for `δ ≤ 1/100` and `t_G ≤ 1200`. The coercivity facts are also
stated in `ℝ` with the capture constants written out, in the form of the finite-rank capture
theorems.

`ε₄` bounds the cosine, in the ball energy inner product, between the span of the captured modes
and the modes orthogonal to them for the shifted compensation. Its value bounds both
certificate forms: the Loewner bound on the Gram of the eigen-residuals and the norm bound
`|w| / √λ_min(G_E)` with `wⱼ = ‖rⱼ‖_E / λ̄ⱼ`.

The margins behind the values, measured in float64 on the stored data: `ε_U = 7/5000000` keeps
20 percent of the residual energy of the frozen candidate as margin (its residual norm is
`1.2768e-6`); at the frozen `a` and `r₀` the budget `ε_U + M₃ r₀² ≤ a r₀` has slack `6.4e-9`,
about 0.5 percent of `a r₀`, one pool shared by `ε_U`, `K₇`, `A` and `I`, and `a r₀² ≤ 4 b r₁²`
has slack `3.1e-13`. The window `t_G ≤ 1200` lies 12 percent above the crude bound `1069.5` of
the odd solves, and `δ ≤ 1/100` far above their residual (below `6e-4`). The values `ε₄` are the
norm form with a margin of 5 percent (`Computation/Closure/eps4-forms.py`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Frozen

/-- Bound `ε_U` of the Euclidean `L²` norm of the stationary residual of the frozen candidate. -/
def epsU : ℚ := 7 / 5000000

/-- Bound of the compactified residual energy; `22³` times it is `ε_U²`. -/
def residualEnergyBound : ℚ := epsU ^ 2 / 22 ^ 3

/-- Fluid compensation margin `η₁`: `Q + sym ∇Ū ≥ -η₁ I`. -/
def eta1 : ℚ := 199 / 1000

/-- Upper bound `λ_Q` of the largest eigenvalue of the compensation matrix `Q`. -/
def lambdaQ : ℚ := 9 / 2

/-- Shift `δ_Q` with `Q ≥ -δ_Q I`, so that `Q + δ_Q 1_{B(0,32)} I` is positive semidefinite. -/
def deltaQ : ℚ := 1 / 5000

/-- Radius of the ball carrying the compensation and the capture modes. -/
def ballRadius : ℚ := 32

/-- Weight `η₂` of the ball energy norm `‖∇u‖² + η₂ ‖u‖²`. -/
def eta2 : ℚ := 1 / 200

/-- Bessel-root cut: every mode with root below it is captured. -/
def besselCut : ℚ := 100

/-- Tail bound `K₅` of the shifted compensation on the modes beyond the cut. -/
def k5 : ℚ := (lambdaQ + deltaQ) / (eta2 + besselCut ^ 2 / ballRadius ^ 2)

/-- One-sided Gram mismatch `ε₃`: the Gram of the captured modes is at least `(1 - ε₃) Λ`. -/
def eps3 : ℚ := 1 / 100000000

/-- Capture constant `K₆` on the even modes orthogonal to the captured ones. -/
def k6Even : ℚ := 1089 / 2500

/-- Angle bound `ε₄` of the even captured modes. -/
def eps4Even : ℚ := 3 / 200

/-- Projection bound `p₀` of the even captured modes: `∑ⱼ ⟨f, Qψ̄ⱼ⟩² / λ̄ⱼ ≤ p₀ ‖f‖²`. -/
def p0Even : ℚ := 329 / 5

/-- Upper bound of the largest even approximate eigenvalue `λ̄ⱼ`. -/
def eigenvalueMaxEven : ℚ := 1466 / 125

/-- Even gradient capture constant `M₁ = K₅ + K₆ / (1 - ε₄²)`. -/
def m1Even : ℚ := k5 + k6Even / (1 - eps4Even ^ 2)

/-- Even mass capture constant `M₂ = η₂ M₁ + ε₃ p₀ / (1 - ε₃)`. -/
def m2Even : ℚ := eta2 * m1Even + eps3 * p0Even / (1 - eps3)

/-- Capture constant `K₆` on the odd modes orthogonal to the captured ones. -/
def k6Odd : ℚ := 1113 / 2500

/-- Angle bound `ε₄` of the odd captured modes. -/
def eps4Odd : ℚ := 29 / 2000

/-- Projection bound `p₀` of the odd captured modes: `∑ⱼ ⟨f, Qψ̄ⱼ⟩² / λ̄ⱼ ≤ p₀ ‖f‖²`. -/
def p0Odd : ℚ := 261

/-- Bound of the largest eigenvalue of the Gram of `Qψ̄ⱼ / λ̄ⱼ` (odd sector). -/
def gramOdd : ℚ := 301 / 50

/-- Upper bound of the largest odd approximate eigenvalue `λ̄ⱼ`. -/
def eigenvalueMaxOdd : ℚ := 42873 / 1000

/-- Odd gradient capture constant `M₁ = K₅ + K₆ / (1 - ε₄²)`. -/
def m1Odd : ℚ := k5 + k6Odd / (1 - eps4Odd ^ 2)

/-- Odd mass capture constant `M₂ = η₂ M₁ + ε₃ p₀ / (1 - ε₃)`. -/
def m2Odd : ℚ := eta2 * m1Odd + eps3 * p0Odd / (1 - eps3)

/-- Bound `g` of the largest eigenvalue of the Gram of `Qψ̄ⱼ / λ̄ⱼ` (even sector). -/
def gram : ℚ := 139 / 25

/-- Upper bound of `√g`. -/
def sqrtGram : ℚ := 235797 / 100000

/-- Bound `A` with `∑ⱼ ‖∇φⱼ‖²_{L^∞, op} ≤ A²` for the even finite-rank fields. -/
def operatorNorm : ℚ := 51 / 200

/-- Bound `I` with `∑ᵢ ∑ⱼ ‖∇φⱼ · φᵢ‖² ≤ I²` for the even finite-rank fields. -/
def interactionNorm : ℚ := 693 / 1000

/-- Nonlinear constant `M₃ = √g A + g I`, with the upper bound of `√g`. -/
def m3 : ℚ := sqrtGram * operatorNorm + gram * interactionNorm

/-- Operator-form residual constant `K₇` of the even finite-rank fields. -/
def k7 : ℚ := 1 / 250

/-- Mass coercivity `a` of the corrected profile form. -/
def massCoercivity : ℚ := 4251 / 100000

/-- Gradient coercivity `b` of the corrected profile form. -/
def gradientCoercivity : ℚ := 103 / 1000

/-- `L²` radius `r₀` of the profile correction. -/
def r0 : ℚ := 83 / 2500000

/-- Gradient radius `r₁` of the profile correction. -/
def r1 : ℚ := 107 / 10000000

/-- `L²` norm bound `G^U` of the even finite-rank map. -/
def mapNorm : ℚ := 447 / 100

/-- Pointwise bound `G^U_∞` of the even finite-rank map. -/
def pointwiseMapNorm : ℚ := 159 / 1000

/-- Pointwise gradient bound `G^U_∇` (Frobenius) of the even finite-rank map. -/
def gradientMapNorm : ℚ := 311 / 1000

/-- Weight `c` of the odd energy norm `‖∇h‖² + c ‖h‖²`. -/
def energyWeight : ℚ := 493 / 1000

/-- Odd capture constant `1 - θ = 1 - M₁`. -/
def oddCapture : ℚ := 1 - m1Odd

/-- Bound `ε` of the perturbation of the linearized operator by the profile correction. -/
def epsDet : ℚ := 93 / 2500000

/-- Largest residual `δ` of the odd finite-rank solves allowed by the determinant window. -/
def detResidualMax : ℚ := 1 / 100

/-- Largest bound `t_G` of `h ↦ h + G h` allowed by the determinant window. -/
def tGMax : ℚ := 1200

/-- `22³` times the energy bound is the square of the residual bound. -/
theorem pow_three_mul_residualEnergyBound :
    (22 : ℝ) ^ 3 * residualEnergyBound = (epsU : ℝ) ^ 2 := by
  norm_num [residualEnergyBound, epsU]

/-- The even projection bound dominates the largest eigenvalue times the Gram bound. -/
theorem eigenvalueMaxEven_mul_gram_le : eigenvalueMaxEven * gram ≤ p0Even := by
  norm_num [eigenvalueMaxEven, gram, p0Even]

/-- The odd projection bound dominates the largest eigenvalue times the Gram bound. -/
theorem eigenvalueMaxOdd_mul_gramOdd_le : eigenvalueMaxOdd * gramOdd ≤ p0Odd := by
  norm_num [eigenvalueMaxOdd, gramOdd, p0Odd]

/-- The mass coercivity is at most `1/4 - η₁ - M₂ - K₇` (even sector). -/
theorem massCoercivity_le : massCoercivity ≤ 1 / 4 - eta1 - m2Even - k7 := by
  norm_num [massCoercivity, eta1, m2Even, m1Even, k5, lambdaQ, deltaQ, eta2, besselCut,
    ballRadius, k6Even, eps4Even, eps3, p0Even, k7]

/-- The mass coercivity in `ℝ`, with the even capture constants written out. -/
theorem cast_massCoercivity_le : (massCoercivity : ℝ) ≤ 1 / 4 - (eta1 : ℝ) -
    ((eta2 : ℝ) * ((k5 : ℝ) + (k6Even : ℝ) / (1 - (eps4Even : ℝ) ^ 2)) +
      (eps3 : ℝ) * (p0Even : ℝ) / (1 - (eps3 : ℝ))) - (k7 : ℝ) := by
  have h : ((massCoercivity : ℚ) : ℝ) ≤ ((1 / 4 - eta1 - m2Even - k7 : ℚ) : ℝ) := by
    exact_mod_cast massCoercivity_le
  push_cast [m2Even, m1Even] at h
  exact h

/-- The gradient coercivity is at most `1 - M₁` (even sector). -/
theorem gradientCoercivity_le : gradientCoercivity ≤ 1 - m1Even := by
  norm_num [gradientCoercivity, m1Even, k5, lambdaQ, deltaQ, eta2, besselCut, ballRadius,
    k6Even, eps4Even]

/-- The gradient coercivity in `ℝ`, with the even capture constant written out. -/
theorem cast_gradientCoercivity_le : (gradientCoercivity : ℝ) ≤
    1 - ((k5 : ℝ) + (k6Even : ℝ) / (1 - (eps4Even : ℝ) ^ 2)) := by
  have h : ((gradientCoercivity : ℚ) : ℝ) ≤ ((1 - m1Even : ℚ) : ℝ) := by
    exact_mod_cast gradientCoercivity_le
  push_cast [m1Even] at h
  exact h

/-- `sqrtGram` bounds `√g` from above. -/
theorem sqrt_gram_le : Real.sqrt (gram : ℝ) ≤ sqrtGram :=
  Real.sqrt_le_iff.mpr ⟨by norm_num [sqrtGram], by norm_num [gram, sqrtGram]⟩

/-- The budget `ε + (√g A + g I) r₀² ≤ a r₀` of the finite-rank correction theorem. -/
theorem budget :
    (epsU : ℝ) + (Real.sqrt gram * operatorNorm + gram * interactionNorm) * (r0 : ℝ) ^ 2 ≤
      massCoercivity * r0 := by
  have h : (epsU : ℝ) + (sqrtGram * operatorNorm + gram * interactionNorm) * (r0 : ℝ) ^ 2 ≤
      massCoercivity * r0 := by
    norm_num [epsU, sqrtGram, operatorNorm, gram, interactionNorm, r0, massCoercivity]
  refine le_trans ?_ h
  gcongr
  all_goals first | exact sqrt_gram_le | norm_num [operatorNorm]

/-- The gradient budget `a r₀² ≤ 4 b r₁²` of the finite-rank correction theorem. -/
theorem gradient_budget :
    (massCoercivity : ℝ) * (r0 : ℝ) ^ 2 ≤ 4 * gradientCoercivity * (r1 : ℝ) ^ 2 := by
  norm_num [massCoercivity, r0, gradientCoercivity, r1]

/-- The odd energy weight satisfies `(1 - θ) c ≤ 1/4 - η₁ - M₂`. -/
theorem oddCapture_mul_energyWeight_le : oddCapture * energyWeight ≤ 1 / 4 - eta1 - m2Odd := by
  norm_num [oddCapture, energyWeight, eta1, m2Odd, m1Odd, k5, lambdaQ, deltaQ, eta2, besselCut,
    ballRadius, k6Odd, eps4Odd, eps3, p0Odd]

/-- For `δ ≤ 1/100` and `t_G ≤ 1200` the determinant margin `1 - θ - δ - ε t_G` is positive. -/
theorem determinant_margin_pos {δ t : ℝ} (hδ : δ ≤ detResidualMax) (ht : t ≤ tGMax) :
    0 < (oddCapture : ℝ) - δ - epsDet * t := by
  have h : (0 : ℝ) < oddCapture - detResidualMax - epsDet * tGMax := by
    norm_num [oddCapture, m1Odd, k5, lambdaQ, deltaQ, eta2, besselCut, ballRadius, k6Odd,
      eps4Odd, detResidualMax, epsDet, tGMax]
  have hε : (0 : ℝ) ≤ epsDet := by norm_num [epsDet]
  nlinarith [mul_le_mul_of_nonneg_left ht hε]

end NavierStokes.Nonuniqueness.Frozen
