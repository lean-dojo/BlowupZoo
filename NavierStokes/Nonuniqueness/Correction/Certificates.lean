/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.EvenCaptureCertificate
public import NavierStokes.Nonuniqueness.Ball.ModeIntegrals
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.LinearizedResidual
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Pressure
public import NavierStokes.Nonuniqueness.Profile.FrozenCandidate

/-!
# Numerical certificates of the profile correction on balls

The bounded-domain correction of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.3) rests on
numerical facts about the frozen candidate `Ū`, the compensation `Q`, the approximate even
eigenfunctions `ψ̄_j` of the capture problem with the capture eigenvalues
`λ̃_j = (1 - κ) λ̄_j` (`evenCaptureEigenvalue`), and nineteen even
finite-rank fields `φ_j` with pressures `π_j`. `ProfileCertificates F` collects them for a family
`F` of decaying finite-rank fields:

* the compactified residual energy of `Ū` is at most `Frozen.residualEnergyBound`, so the
  stationary residual has Euclidean `L²` norm at most `ε_U` (equation (4.65));
* the fluid compensation `sym ∇Ū + Q ≥ -η₁` holds off the origin with `η₁ = 199/1000`
  (equation (4.71), with the `η₁` of arXiv v2);
* the finite certificates `Ball.EvenCaptureCertificate` of the even capture estimate
  `∫ ⟨Q u, u⟩ - ∑ⱼ ⟨u, Q ψ̄ⱼ⟩² / λ̃ⱼ ≤ M₁ ‖∇u‖² + M₂ ‖u‖²` on the balls `B(0, ρ)`, `ρ ≥ 32`
  (the bound of `I₁ + I₂` in the proof of Lemma 3), which include the Gram bound `g` of
  `qⱼ = λ̃ⱼ⁻¹ Q ψ̄ⱼ` (the constant `Θ_Q` of equation (4.32));
* the derivative matrices of the fields have pointwise operator norms `Aⱼ` with `∑ⱼ Aⱼ² ≤ A²`,
  and the interactions satisfy `∑ᵢ ∑ⱼ ‖∇φⱼ · φᵢ‖² ≤ I²` (equation (4.31));
* the residuals `r̃ⱼ = L_Ū φⱼ + ∇πⱼ - Q ψ̄ⱼ` of the fields, with the Leray projection left out, have
  Gram matrix at most `K₇² / g`, which bounds the operator form of `K₇` by `K₇`.

The norms of the last two items are Euclidean on `ℝ³` and independent of the radius. The
constants are the frozen rationals of `Nonuniqueness.Frozen`.

Normalization. Every integral is taken in Lebesgue measure. The approximate eigenfunctions
`ψ̄ⱼ = evenApproximateEigenfunction j` have energy `∫_{B(0,32)} |∇ψ̄ⱼ|² + η₂ |ψ̄ⱼ|²` equal to `1`
up to the rounding of the eigenvector tables, and the fields `F j` are least-squares solutions of
`L_Ū φⱼ + ∇πⱼ = Q ψ̄ⱼ` for these `ψ̄ⱼ`: the frozen `A`, `I`, `K₇` and `g` are their values in this
normalization. The fields stored in `Computation/FiniteRank/Data` are least-squares solutions of
the equation with the right side `-√(4π) Q ψ̄ⱼ` (the eigenvector tables are normalized in
Euclidean volume divided by `4π`), so `F j` is `-(4π)^(-1/2)` times the stored velocity and
pressure, the pressure in the sign of Assumption 1; for the stored fields themselves `A`, `I` and
the residual Gram matrix are `√(4π)`, `4π` and `4π` times larger. The Gram matrix of the
whole-space capture vectors `evenCaptureVector` is the ball Gram matrix of the capture certificate
(`gram_evenCaptureVector`).

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3).
  The proof of Lemma 3 (the bound of `I₁ + I₂`) and equations (4.31), (4.32), (4.65) and (4.71).
-/

@[expose] public noncomputable section

open MeasureTheory Metric SobolevSpace SobolevSpace.GraphSpace
open NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.Ball
  NavierStokes.Nonuniqueness.FiniteRank
open scoped ENNReal Sobolev RealInnerProductSpace Matrix

namespace NavierStokes.SpectralProfile

/-- A compensation operator applied to a measurable field is measurable. -/
theorem CompensationCoefficients.measurable_cartesianOperator_apply {M L : ℕ}
    (Q : CompensationCoefficients M L) {v : ℝ^3 → ℝ^3} (hv : Measurable v) :
    Measurable fun x ↦ Q.cartesianOperator x (v x) :=
  isBoundedBilinearMap_apply.continuous.measurable.comp
    (Q.measurable_cartesianOperator.prodMk hv)

end NavierStokes.SpectralProfile

namespace NavierStokes.Nonuniqueness

set_option linter.missingDocs true

/-- The compensated approximate even eigenfunction `Q ψ̄ⱼ` of the capture problem. -/
def evenCompensatedEigenfunction (j : Fin 19) (x : ℝ^3) : ℝ^3 :=
  publishedCompensation.cartesianOperator x (evenApproximateEigenfunction j x)

/-- Evaluation of the compensated eigenfunctions. -/
theorem evenCompensatedEigenfunction_apply (j : Fin 19) (x : ℝ^3) :
    evenCompensatedEigenfunction j x =
      publishedCompensation.cartesianOperator x (evenApproximateEigenfunction j x) :=
  rfl

/-- The compensated eigenfunctions vanish where the compensation does, outside `B(0, 32)`. -/
theorem evenCompensatedEigenfunction_eq_zero_of_le (j : Fin 19) {x : ℝ^3} (hx : 32 ≤ ‖x‖) :
    evenCompensatedEigenfunction j x = 0 := by
  rw [evenCompensatedEigenfunction, publishedCompensation.cartesianOperator_eq_zero_of_le hx,
    zero_apply]

/-- The approximate even eigenfunctions are continuous. -/
theorem continuous_evenApproximateEigenfunction (j : Fin 19) :
    Continuous (evenApproximateEigenfunction j) := by
  unfold evenApproximateEigenfunction evenBasisCombination evenBasisFunction
  refine continuous_finsetSum _ fun i _ ↦ ?_
  have h := continuous_besselBasis 32 (evenMode i).kind (evenMode i).degree (evenRoot i)
  fun_prop

/-- The compensated eigenfunctions are measurable. -/
theorem measurable_evenCompensatedEigenfunction (j : Fin 19) :
    Measurable (evenCompensatedEigenfunction j) :=
  publishedCompensation.measurable_cartesianOperator_apply
    (continuous_evenApproximateEigenfunction j).measurable

/-- The compensated eigenfunctions are bounded. -/
theorem exists_norm_evenCompensatedEigenfunction_le (j : Fin 19) :
    ∃ C, ∀ x, ‖evenCompensatedEigenfunction j x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℝ^3) 32).exists_bound_of_continuousOn
    (continuous_evenApproximateEigenfunction j).continuousOn
  refine ⟨publishedCompensation.operatorBudget * max C 0, fun x ↦ ?_⟩
  by_cases hx : 32 ≤ ‖x‖
  · rw [evenCompensatedEigenfunction_eq_zero_of_le j hx, norm_zero]
    exact mul_nonneg publishedCompensation.operatorBudget_nonneg (le_max_right _ _)
  · have hmem : x ∈ closedBall (0 : ℝ^3) 32 := by
      rw [mem_closedBall, dist_zero_right]
      exact (not_le.mp hx).le
    exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
      (publishedCompensation.norm_cartesianOperator_le x) ((hC x hmem).trans (le_max_left _ _))
      (norm_nonneg _) publishedCompensation.operatorBudget_nonneg))

/-- The compensated eigenfunctions belong to every whole-space `Lᵖ`. -/
theorem memLp_evenCompensatedEigenfunction (j : Fin 19) (p : ℝ≥0∞) :
    MemLp (evenCompensatedEigenfunction j) p volume := by
  obtain ⟨C, hC⟩ := exists_norm_evenCompensatedEigenfunction_le j
  have htop : MemLp (evenCompensatedEigenfunction j) ∞ volume :=
    memLp_top_of_bound (measurable_evenCompensatedEigenfunction j).aestronglyMeasurable C
      (Filter.Eventually.of_forall hC)
  have hsupport : ∀ x : ℝ^3, x ∉ closedBall (0 : ℝ^3) 32 →
      evenCompensatedEigenfunction j x = 0 := by
    intro x hx
    apply evenCompensatedEigenfunction_eq_zero_of_le
    exact (not_le.mp (by simpa only [mem_closedBall, dist_zero_right] using hx)).le
  exact MemLp.mono_exponent_of_measure_support_ne_top htop hsupport
    (isCompact_closedBall (0 : ℝ^3) 32).measure_lt_top.ne le_top

/-- The capture vectors `qⱼ = λ̃ⱼ⁻¹ Q ψ̄ⱼ` as whole-space `L²` fields. -/
def evenCaptureVector (j : Fin 19) : Lp (ℝ^3) 2 (volume : Measure (ℝ^3)) :=
  (evenCaptureEigenvalue j)⁻¹ •
    (memLp_evenCompensatedEigenfunction j 2).toLp (evenCompensatedEigenfunction j)

/-- The capture vectors have the scaled compensated eigenfunctions as representatives. -/
theorem evenCaptureVector_ae (j : Fin 19) :
    (evenCaptureVector j : ℝ^3 → ℝ^3) =ᵐ[volume]
      fun x ↦ (evenCaptureEigenvalue j)⁻¹ • evenCompensatedEigenfunction j x := by
  filter_upwards [Lp.coeFn_smul (evenCaptureEigenvalue j)⁻¹
    ((memLp_evenCompensatedEigenfunction j 2).toLp (evenCompensatedEigenfunction j)),
    (memLp_evenCompensatedEigenfunction j 2).coeFn_toLp] with x hx hy
  rw [evenCaptureVector, hx, Pi.smul_apply, hy]

/-- The entries of the Gram matrix of the capture vectors are the compensated Gram integrals on
`B(0, 32)`, divided by the two eigenvalues. -/
theorem gram_evenCaptureVector_apply (i j : Fin 19) :
    Matrix.gram ℝ evenCaptureVector i j =
      (evenCaptureEigenvalue i)⁻¹ * (evenCaptureEigenvalue j)⁻¹ *
        ∫ x in ball (0 : ℝ^3) 32,
          ⟪evenCompensatedEigenfunction i x, evenCompensatedEigenfunction j x⟫ := by
  rw [Matrix.gram_apply, L2.inner_def]
  have hcongr : (fun x ↦ ⟪(evenCaptureVector i : ℝ^3 → ℝ^3) x,
      (evenCaptureVector j : ℝ^3 → ℝ^3) x⟫) =ᵐ[volume]
      fun x ↦ (evenCaptureEigenvalue i)⁻¹ * (evenCaptureEigenvalue j)⁻¹ *
        ⟪evenCompensatedEigenfunction i x, evenCompensatedEigenfunction j x⟫ := by
    filter_upwards [evenCaptureVector_ae i, evenCaptureVector_ae j] with x hi hj
    rw [hi, hj, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [integral_congr_ae hcongr, integral_const_mul]
  congr 1
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
  have hle : 32 ≤ ‖x‖ := by simpa only [mem_ball, dist_zero_right, not_lt] using hx
  rw [evenCompensatedEigenfunction_eq_zero_of_le i hle, inner_zero_left]

/-- The Gram matrix of the capture vectors is the ball Gram matrix of the capture certificate. -/
theorem gram_evenCaptureVector :
    Matrix.gram ℝ evenCaptureVector =
      ballProjectionGram evenApproximateEigenfunction evenCaptureEigenvalue := by
  ext i j
  rw [gram_evenCaptureVector_apply, ballProjectionGram, Matrix.of_apply, div_eq_inv_mul, mul_inv]
  rfl

variable {M L : ℕ}

/-- The residual `r̃ⱼ = L_Ū φⱼ + ∇πⱼ - Q ψ̄ⱼ` of the finite-rank field
`φⱼ = (F j).cartesianVelocity` with pressure `πⱼ = (F j).cartesianPressure`, where `L_Ū` is the
linearization of the stationary operator at the frozen candidate. The Leray projection is not
applied. -/
def evenFieldResidual (F : Fin 19 → DecayingCoefficients M L) (j : Fin 19) (x : ℝ^3) : ℝ^3 :=
  stationaryVelocityLinearization frozenCandidate.cartesianVelocity (F j).cartesianVelocity x +
    gradient (F j).cartesianPressure x - evenCompensatedEigenfunction j x

/-- The residual of a decaying field of positive scale has finite energy. -/
theorem memLp_two_evenFieldResidual (F : Fin 19 → DecayingCoefficients M L) (j : Fin 19)
    (hF : 0 < (F j).scale) : MemLp (evenFieldResidual F j) 2 volume := by
  have hlin := (F j).memLp_two_linearizedVelocityResidual frozenCandidate hF
    (by rw [frozenCandidate_scale]; norm_num) 0
  have heq : (F j).linearizedVelocityResidual frozenCandidate 0 = fun x ↦
      stationaryVelocityLinearization frozenCandidate.cartesianVelocity
        (F j).cartesianVelocity x := by
    funext x
    simp only [DecayingCoefficients.linearizedVelocityResidual,
      SpectralProfile.linearizedVelocityResidual, zero_smul, sub_zero]
  have hlin' : MemLp (fun x ↦ stationaryVelocityLinearization frozenCandidate.cartesianVelocity
      (F j).cartesianVelocity x) 2 volume := heq ▸ hlin
  have hp : MemLp (gradient (F j).cartesianPressure) 2 volume := by
    simpa only [domainMeasure, Measure.restrict_univ] using
      (F j).memLp_two_gradient_cartesianPressure hF
  exact (hlin'.add hp).sub (memLp_evenCompensatedEigenfunction j 2)

/-- The Gram bound `K₇² / g` of the residuals: with the Gram bound `g` of the capture vectors,
the residual term of the profile form is at most `√(g · K₇² / g) = K₇` times the squared mass. -/
def residualGramBound : ℚ := Frozen.k7 ^ 2 / Frozen.gram

/-- The numerical certificates of the bounded-domain profile correction for the family `F` of
even finite-rank fields (HWY Section 4.3). Each field is the statement certified by one
certificate package: `residual_energy` (residual energy), `fluid_compensation` (fluid
compensation), `even_capture` (the finite capture certificates), and `even_operator`,
`even_interaction`, `even_residual_gram` (the finite-rank fields).
The residuals are those of `L_Ū φⱼ + ∇πⱼ = Q ψ̄ⱼ`, for the approximate eigenfunctions `ψ̄ⱼ`
normalized in Lebesgue measure. -/
structure ProfileCertificates (F : Fin 19 → DecayingCoefficients M L) : Prop where
  /-- The compactified residual energy of the frozen candidate is at most the frozen bound. -/
  residual_energy : frozenCandidate.compactifiedResidualEnergy ≤
    ENNReal.ofReal (Frozen.residualEnergyBound : ℝ)
  /-- The fluid compensation inequality `⟨(∇Ū + Q) v, v⟩ ≥ -η₁ ‖v‖²` off the origin. -/
  fluid_compensation : ∀ x : ℝ^3, x ≠ 0 → ∀ v : ℝ^3, -(199 / 1000 : ℝ) * ‖v‖ ^ 2 ≤
    ⟪fderiv ℝ frozenCandidate.cartesianVelocity x v +
      publishedCompensation.cartesianOperator x v, v⟫
  /-- The finite certificates of the even capture estimate. -/
  even_capture : EvenCaptureCertificate
  /-- Pointwise operator-norm bounds `Aⱼ` of the derivative matrices with `∑ⱼ Aⱼ² ≤ A²`. -/
  even_operator : ∃ A : Fin 19 → ℝ,
    (∀ j x, x ≠ 0 → ‖fderiv ℝ (F j).cartesianVelocity x‖ ≤ A j) ∧
      ∑ j, A j ^ 2 ≤ (Frozen.operatorNorm : ℝ) ^ 2
  /-- The interactions `∑ᵢ ∑ⱼ ‖∇φⱼ · φᵢ‖² ≤ I²`. -/
  even_interaction : ∑ i, ∑ j,
    ∫ x, ‖fderiv ℝ (F j).cartesianVelocity x ((F i).cartesianVelocity x)‖ ^ 2 ≤
      (Frozen.interactionNorm : ℝ) ^ 2
  /-- The Gram matrix of the residuals is at most `K₇² / g`. -/
  even_residual_gram : ∀ c : Fin 19 → ℝ,
    ∫ x, ‖∑ j, c j • evenFieldResidual F j x‖ ^ 2 ≤ (residualGramBound : ℝ) * ∑ j, c j ^ 2

end NavierStokes.Nonuniqueness
