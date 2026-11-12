/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Correction.BallForms
public import PDE.Fluid.NavierStokes.Nonuniqueness.Symmetry
import NavierStokes.Nonuniqueness.Ball.EvenCapture
import PDE.Fluid.NavierStokes.Nonuniqueness.Symmetry.Closed
import NavierStokes.Nonuniqueness.Profile.ResidualNodes
import PDE.Spaces.Sobolev.Calculus.Product.MatrixPairing

/-!
# Existence of the profile correction on balls from the certificates

For every ball `B(0, ρ)` with `ρ ≥ 32`, `exists_ball_correction_of_certificates` gives an even
axisymmetric solenoidal correction `U₁ ∈ H¹₀(B(0, ρ))` with `‖U₁‖ ≤ r₀` and `‖∇U₁‖ ≤ r₁` that
solves the bounded-domain correction equation (4.24) of Hou, Wang and Yang
(arXiv:2509.25116v2, Section 4.3) against every even test field, provided the numerical
certificates `ProfileCertificates F` hold for the even finite-rank fields `F`. The radii are the
frozen rationals `Frozen.r0` and `Frozen.r1`, independent of `ρ`.

The proof is `exists_solenoidal_transport_correction_of_finiteRank_on` on the even sector. Its
coercivity hypothesis is HWY (4.20): the fluid compensation gives
`(1/4 - η₁) ‖u‖² + ‖∇u‖² ≤ ⟨L_Ū u + Q u, u⟩`; the profile form equals this form minus
`∫ ⟨Q u, u⟩ - ∑ⱼ ⟨u, Q ψ̄ⱼ⟩² / λ̃ⱼ`, which the even capture estimate
`Ball.even_capture_of_certificates` bounds by `M₁ ‖∇u‖² + M₂ ‖u‖²`, plus the residual term
`∑ⱼ ⟨u, qⱼ⟩ ⟨r̃ⱼ, u⟩`, which the Gram bounds of the capture vectors and of the residuals bound by
`K₇ ‖u‖²`. The nonlinear estimate (4.28) comes from the Gram bound `g`, the
operator bound `A` and the interaction bound `I`; the residual bound `ε_U` from the residual
energy certificate. The closing inequalities `ε_U + (√g A + g I) r₀² ≤ a r₀` and `a r₀² ≤ 4 b r₁²`
are the frozen arithmetic of `Frozen.budget` and `Frozen.gradient_budget`.

## Implementation notes

The paper solves the quadratic of Assumption 6 for the radii `x₀ᵁ` and `x₁ᵁ` of the invariant ball;
we fix rational radii instead, so Assumption 6 becomes the two closing inequalities above, checked
in exact arithmetic. As in the verification of Section 4.5, we work in the even axisymmetric sector,
where the capture estimate is certified, and test against even fields only.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v2](https://arxiv.org/abs/2509.25116v2).
  Section 4.3: equations (4.20), (4.24) and (4.28), and the fixed point (4.37) on balls.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Classics in Mathematics, Springer, Berlin, 2001,
  [doi:10.1007/978-3-642-61798-0](https://doi.org/10.1007/978-3-642-61798-0).
  Topological fixed point theorems and their application.
* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Pure and Applied Mathematics
  140, Academic Press, New York, 2003, [Zbl 1098.46001](https://zbmath.org/?q=an:1098.46001).
  Compact imbeddings of Sobolev spaces.
-/

@[expose] public noncomputable section

open MeasureTheory Metric SobolevSpace SobolevSpace.GraphSpace
open NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.Ball
  NavierStokes.Nonuniqueness.FiniteRank
open scoped ENNReal Sobolev RealInnerProductSpace Matrix

namespace NavierStokes.Nonuniqueness

set_option linter.missingDocs true

local notation "Vb" ρ => IncompressibleFlow.SolenoidalSpace
  (ZeroBoundaryVectorSpace.divergence (n := 3) (Ω := Metric.ball (0 : ℝ^3) ρ))

variable {M L : ℕ}

/-! ### Pairings on the ball -/

/-- The ball pairing is the `L²` pairing of the restriction with the field. -/
theorem ballPairing_apply_eq_inner (ρ : ℝ) (f : Lp (ℝ^3) 2 (volume : Measure (ℝ^3)))
    (v : Vb ρ) :
    ballPairing ρ f v = ⟪LpToLpRestrictCLM (ℝ^3) (ℝ^3) ℝ volume 2 (ball (0 : ℝ^3) ρ) f,
      ZeroBoundaryVectorSpace.toLp (v : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3))⟫ :=
  rfl

/-- The ball pairing is additive in the field. -/
theorem ballPairing_add_apply (ρ : ℝ) (f g : Lp (ℝ^3) 2 (volume : Measure (ℝ^3))) (v : Vb ρ) :
    ballPairing ρ (f + g) v = ballPairing ρ f v + ballPairing ρ g v := by
  simp only [ballPairing_apply_eq_inner, map_add, inner_add_left]

/-- The ball pairing is linear in the field. -/
theorem ballPairing_sum_smul_apply (ρ : ℝ) (c : Fin 19 → ℝ)
    (f : Fin 19 → Lp (ℝ^3) 2 (volume : Measure (ℝ^3))) (v : Vb ρ) :
    ballPairing ρ (∑ j, c j • f j) v = ∑ j, c j * ballPairing ρ (f j) v := by
  simp only [ballPairing_apply_eq_inner, map_sum, map_smul, sum_inner, real_inner_smul_left]

/-- The ball pairing is bounded by the whole-space norm of the field. -/
theorem abs_ballPairing_le (ρ : ℝ) (f : Lp (ℝ^3) 2 (volume : Measure (ℝ^3))) (v : Vb ρ) :
    |ballPairing ρ f v| ≤
      ‖f‖ * ‖ZeroBoundaryVectorSpace.toLp (v : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3))‖ := by
  rw [ballPairing_apply_eq_inner]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_Lp_toLp_restrict_le _ f) (norm_nonneg _))

/-- The capture coefficient of a solenoidal field is `λ̃ⱼ⁻¹` times its pairing with
`Q ψ̄ⱼ`. -/
theorem inner_ballCaptureCoordinates_eq_ballPairing (ρ : ℝ) (j : Fin 19) (u : Vb ρ) :
    ⟪ballCaptureCoordinates ρ j, solenoidalMassCoordinates u⟫ =
      (evenCaptureEigenvalue j)⁻¹ *
        ballPairing ρ (evenCompensatedEigenfunctionL2 j) u := by
  rw [inner_ballCaptureCoordinates_solenoidalMassCoordinates,
    ballPairing_evenCompensatedEigenfunctionL2]

/-! ### The residual term -/

/-- The squared norm of a combination of the residual classes is the integral of the squared
norm of the combination of the residuals. -/
theorem norm_sq_sum_smul_evenFieldResidualL2 (F : Fin 19 → DecayingCoefficients M L)
    (hF : ∀ j, 0 < (F j).scale) (c : Fin 19 → ℝ) :
    ‖∑ j, c j • evenFieldResidualL2 F hF j‖ ^ 2 =
      ∫ x, ‖∑ j, c j • evenFieldResidual F j x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun j ↦ c j • evenFieldResidualL2 F hF j,
    ae_all_iff.mpr fun j ↦ Lp.coeFn_smul (c j) (evenFieldResidualL2 F hF j),
    ae_all_iff.mpr fun j ↦ (memLp_two_evenFieldResidual F j (hF j)).coeFn_toLp] with x hs hsm hr
  have hx : (∑ j, c j • evenFieldResidualL2 F hF j : Lp (ℝ^3) 2 (volume : Measure (ℝ^3))) x =
      ∑ j, c j • evenFieldResidual F j x := by
    rw [hs]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsm j, Pi.smul_apply, evenFieldResidualL2, hr j]
  rw [hx, real_inner_self_eq_norm_sq]

/-- The Gram bound of the residuals and of the capture vectors multiply to `K₇²`. -/
theorem residualGramBound_mul_gram : (residualGramBound : ℝ) * Frozen.gram = Frozen.k7 ^ 2 := by
  norm_num [residualGramBound, Frozen.k7, Frozen.gram]

/-- The residual term of the profile form is at most `K₇ ‖u‖²` when its coefficients satisfy the
Bessel bound `∑ⱼ cⱼ² ≤ g ‖u‖²`. -/
theorem abs_sum_mul_ballPairing_evenFieldResidualL2_le (F : Fin 19 → DecayingCoefficients M L)
    (hF : ∀ j, 0 < (F j).scale) (h : ProfileCertificates F) (ρ : ℝ) (u : Vb ρ)
    (c : Fin 19 → ℝ)
    (hc : ∑ j, c j ^ 2 ≤ (Frozen.gram : ℝ) *
      ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2) :
    |∑ j, c j * ballPairing ρ (evenFieldResidualL2 F hF j) u| ≤
      (Frozen.k7 : ℝ) * ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 := by
  set U := ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3))‖
  have hk7 : (0 : ℝ) ≤ Frozen.k7 := by norm_num [Frozen.k7]
  have hgr : (0 : ℝ) ≤ residualGramBound := by
    norm_num [residualGramBound, Frozen.k7, Frozen.gram]
  have hnorm : ‖∑ j, c j • evenFieldResidualL2 F hF j‖ ≤ Frozen.k7 * U := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hk7 (norm_nonneg _))).mp
    rw [norm_sq_sum_smul_evenFieldResidualL2]
    calc _ ≤ (residualGramBound : ℝ) * ∑ j, c j ^ 2 := h.even_residual_gram c
      _ ≤ (residualGramBound : ℝ) * ((Frozen.gram : ℝ) * U ^ 2) :=
          mul_le_mul_of_nonneg_left hc hgr
      _ = (Frozen.k7 * U) ^ 2 := by rw [← mul_assoc, residualGramBound_mul_gram]; ring
  rw [← ballPairing_sum_smul_apply]
  calc _ ≤ ‖∑ j, c j • evenFieldResidualL2 F hF j‖ * U := abs_ballPairing_le ρ _ u
    _ ≤ Frozen.k7 * U * U := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
    _ = _ := by ring

/-! ### Gram, operator and interaction bounds on the ball -/

/-- The Gram matrix of the capture coordinates on the ball is at most `g`. -/
theorem dotProduct_gram_ballCaptureCoordinates_le [EvenCaptureCertificate] (ρ : ℝ)
    (c : Fin 19 → ℝ) :
    c ⬝ᵥ (Matrix.gram ℝ (ballCaptureCoordinates ρ)) *ᵥ c ≤ (Frozen.gram : ℝ) * ∑ j, c j ^ 2 := by
  have h₁ := Matrix.star_dotProduct_gram_mulVec (𝕜 := ℝ) (ballCaptureCoordinates ρ) c c
  have h₂ := Matrix.star_dotProduct_gram_mulVec (𝕜 := ℝ) evenCaptureVector c c
  simp only [star_trivial] at h₁ h₂
  have hsum : ∑ i, c i • ballCaptureCoordinates ρ i =
      Lp.restrictCoordinates (ball (0 : ℝ^3) ρ) (∑ i, c i • evenCaptureVector i) := by
    simp only [ballCaptureCoordinates, map_sum, map_smul]
  rw [h₁, hsum, real_inner_self_eq_norm_sq]
  have h := EvenCaptureCertificate.gram c
  rw [← gram_evenCaptureVector] at h
  refine le_trans ?_ h
  rw [h₂, real_inner_self_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (Lp.norm_restrictCoordinates_le _ _) 2

/-- A pointwise operator-norm bound of the derivative off the origin bounds the transport by the
derivative matrix on the ball. -/
theorem norm_l2MatrixTransport_ballFieldGradient_le (F : Fin 19 → DecayingCoefficients M L)
    (ρ : ℝ) (j : Fin 19) {A : ℝ}
    (hA : ∀ x : ℝ^3, x ≠ 0 → ‖fderiv ℝ (F j).cartesianVelocity x‖ ≤ A) :
    ‖ContinuousLinearMap.l2MatrixTransport (ballFieldGradient F ρ ∞ j)‖ ≤ A := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA (EuclideanSpace.single 0 1) (by
    rw [Ne, ← norm_eq_zero, PiLp.norm_single, norm_one]; exact one_ne_zero))
  apply ContinuousLinearMap.norm_l2MatrixTransport_le_of_ae_sum_sq_le _ hA0
  filter_upwards [ae_all_iff.mpr fun ki ↦ ballFieldGradient_ae F ρ ∞ j ki,
    ae_restrict_of_ae (volume.ae_ne (0 : ℝ^3))] with x hx hx0 v
  let w : ℝ^3 := WithLp.toLp 2 v
  have hcoord (k : Fin 3) : ∑ i, ballFieldGradient F ρ ∞ j (k, i) x * v i =
      fderiv ℝ (F j).cartesianVelocity x w k := by
    rw [continuousLinearMap_apply_coordinate]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hx (k, i)]
  simp only [hcoord]
  have hw : ∑ i, v i ^ 2 = ‖w‖ ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]
  rw [hw, ← EuclideanSpace.real_norm_sq_eq]
  calc ‖fderiv ℝ (F j).cartesianVelocity x w‖ ^ 2
      ≤ (‖fderiv ℝ (F j).cartesianVelocity x‖ * ‖w‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ _) 2
    _ ≤ (A * ‖w‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_right (hA x hx0) (norm_nonneg _)) 2
    _ = A ^ 2 * ‖w‖ ^ 2 := by ring

/-- The interaction `‖∇φⱼ · φᵢ‖²` is integrable on the whole space. -/
theorem integrable_norm_sq_fderiv_apply (F : Fin 19 → DecayingCoefficients M L)
    (hF : ∀ j, 0 < (F j).scale) (i j : Fin 19) :
    Integrable fun x ↦ ‖fderiv ℝ (F j).cartesianVelocity x ((F i).cartesianVelocity x)‖ ^ 2 := by
  obtain ⟨C, -, hC⟩ := (F j).exists_global_bound_fderiv_cartesianVelocity (hF j)
  have hmeas : Measurable fun x ↦ fderiv ℝ (F j).cartesianVelocity x
      ((F i).cartesianVelocity x) :=
    isBoundedBilinearMap_apply.continuous.measurable.comp
      ((measurable_fderiv ℝ _).prodMk (F i).continuous_cartesianVelocity.measurable)
  have hφ := ((F i).memLp_two_cartesianVelocity (hF i)).integrable_norm_pow two_ne_zero
  refine (hφ.const_mul (C ^ 2)).mono' (hmeas.norm.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow, abs_norm, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))) 2

/-- The interaction of two finite-rank fields on the ball is at most its whole-space value. -/
theorem norm_sq_l2MatrixTransport_ballFieldCoordinates_le
    (F : Fin 19 → DecayingCoefficients M L) (hF : ∀ j, 0 < (F j).scale) (ρ : ℝ)
    (i j : Fin 19) :
    ‖ContinuousLinearMap.l2MatrixTransport (ballFieldGradient F ρ ∞ j)
        (ballFieldCoordinates F ρ 2 i)‖ ^ 2 ≤
      ∫ x, ‖fderiv ℝ (F j).cartesianVelocity x ((F i).cartesianVelocity x)‖ ^ 2 := by
  rw [ContinuousLinearMap.norm_l2MatrixTransport_apply_sq]
  have hcongr : (fun x ↦ ∑ k, (∑ l, ballFieldGradient F ρ ∞ j (k, l) x *
      ballFieldCoordinates F ρ 2 i l x) ^ 2) =ᵐ[domainMeasure 3 (ball (0 : ℝ^3) ρ)]
      fun x ↦ ‖fderiv ℝ (F j).cartesianVelocity x ((F i).cartesianVelocity x)‖ ^ 2 := by
    filter_upwards [ae_all_iff.mpr fun ki ↦ ballFieldGradient_ae F ρ ∞ j ki,
      ae_all_iff.mpr fun l ↦ ballFieldCoordinates_ae F ρ 2 i l] with x hx hφ
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [continuousLinearMap_apply_coordinate]
    congr 1
    exact Finset.sum_congr rfl fun l _ ↦ by rw [hx (k, l), hφ l]
  rw [integral_congr_ae hcongr]
  exact setIntegral_le_integral (integrable_norm_sq_fderiv_apply F hF i j)
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)

/-! ### Coercivity of the profile form -/

/-- The profile form is the compensated principal form minus the uncaptured part of the
compensation, plus the residual term. -/
theorem profileForm_apply_self_eq (F : Fin 19 → DecayingCoefficients M L)
    (hF : ∀ j, 0 < (F j).scale) (ρ : ℝ) (u : Vb ρ) :
    profileForm F hF ρ u u =
      similarityPrincipalForm isOpen_ball isBounded_ball
          (frozenVelocityCoefficient isOpen_ball isBounded_ball)
          (publishedCompensation.cartesianMultiplier (ball (0 : ℝ^3) ρ))
          (u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3)) (u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3)) -
        ((∫ x in ball (0 : ℝ^3) ρ, ⟪publishedCompensation.cartesianOperator x
            (ZeroBoundaryVectorSpace.toLp (u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3)) x),
            ZeroBoundaryVectorSpace.toLp (u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3)) x⟫) -
          ∑ j, ballPairing ρ (evenCompensatedEigenfunctionL2 j) u ^ 2 /
            evenCaptureEigenvalue j) +
        ∑ j, (evenCaptureEigenvalue j)⁻¹ *
          ballPairing ρ (evenCompensatedEigenfunctionL2 j) u *
            ballPairing ρ (evenFieldResidualL2 F hF j) u := by
  rw [profileForm_apply_eq_ballPairing, similarityPrincipalForm_apply_eq_add _ _ _
    (publishedCompensation.cartesianMultiplier (ball (0 : ℝ^3) ρ)),
    sum_inner_cartesianMultiplier_smul]
  simp only [ballPairing_add_apply, mul_add, Finset.sum_add_distrib, div_eq_inv_mul, sq,
    mul_assoc]
  ring

/-- The arithmetic of the coercivity estimate. -/
private theorem le_sub_add_of_coercive {P I S R X Y a b η m₁ m₂ k : ℝ}
    (hP : (1 / 4 - η) * X + Y ≤ P) (hcapture : I - S ≤ m₁ * Y + m₂ * X) (hR : |R| ≤ k * X)
    (ha : a ≤ 1 / 4 - η - m₂ - k) (hb : b ≤ 1 - m₁) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    a * X + b * Y ≤ P - (I - S) + R := by
  have h₁ := mul_le_mul_of_nonneg_right ha hX
  have h₂ := mul_le_mul_of_nonneg_right hb hY
  have h₃ := neg_abs_le R
  nlinarith

/-- The coercivity of the profile form on the even sector (HWY (4.20)):
`a ‖u‖² + b ‖∇u‖² ≤ ⟨L_Ū u - L_ap u, u⟩` with the frozen constants `a` and `b`. -/
theorem profileForm_coercive (F : Fin 19 → DecayingCoefficients M L)
    (hF : ∀ j, 0 < (F j).scale) (h : ProfileCertificates F) {ρ : ℝ} (hρ : 32 ≤ ρ)
    (u : Vb ρ) (hu : u ∈ Nonuniqueness.evenSector ρ) :
    (Frozen.massCoercivity : ℝ) *
        ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 +
      (Frozen.gradientCoercivity : ℝ) *
        ‖ZeroBoundaryVectorSpace.gradient (u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 ≤
      profileForm F hF ρ u u := by
  have := h.even_capture
  have hprincipal := frozen_similarityPrincipalForm_lower_bound isOpen_ball isBounded_ball
    h.fluid_compensation (u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3))
  have hcapture := even_capture_of_certificates ρ hρ ⟨u, hu⟩
  simp only [← evenCompensatedEigenfunction_apply, ← ballPairing_evenCompensatedEigenfunctionL2]
    at hcapture
  have hc : ∀ j, (evenCaptureEigenvalue j)⁻¹ *
      ballPairing ρ (evenCompensatedEigenfunctionL2 j) u =
        ⟪ballCaptureCoordinates ρ j, solenoidalMassCoordinates u⟫ :=
    fun j ↦ (inner_ballCaptureCoordinates_eq_ballPairing ρ j u).symm
  have hbessel : ∑ j, ((evenCaptureEigenvalue j)⁻¹ *
      ballPairing ρ (evenCompensatedEigenfunctionL2 j) u) ^ 2 ≤
        (Frozen.gram : ℝ) *
          ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 := by
    simp only [hc]
    have := PDE.Analysis.sum_sq_inner_le_of_gram_le (ballCaptureCoordinates ρ)
      (by norm_num [Frozen.gram]) (dotProduct_gram_ballCaptureCoordinates_le ρ)
      (solenoidalMassCoordinates u)
    rwa [norm_solenoidalMassCoordinates] at this
  have hres := abs_sum_mul_ballPairing_evenFieldResidualL2_le F hF h ρ u
    (fun j ↦ (evenCaptureEigenvalue j)⁻¹ *
      ballPairing ρ (evenCompensatedEigenfunctionL2 j) u) hbessel
  have ha := Frozen.cast_massCoercivity_le
  have hb := Frozen.cast_gradientCoercivity_le
  have hη : (Frozen.eta1 : ℝ) = 199 / 1000 := by norm_num [Frozen.eta1]
  rw [← cast_m2Even, hη] at ha
  rw [← cast_m1Even] at hb
  rw [profileForm_apply_self_eq]
  beta_reduce at hres
  exact le_sub_add_of_coercive hprincipal hcapture hres ha hb (sq_nonneg _) (sq_nonneg _)

/-! ### The advecting field -/

/-- The components of a finite-rank field are locally Lipschitz. -/
theorem locallyLipschitz_cartesianVelocity_component (B : DecayingCoefficients M L) (i : Fin 3) :
    LocallyLipschitz fun x ↦ B.cartesianVelocity x i :=
  (EuclideanSpace.proj i : ℝ^3 →L[ℝ] ℝ).lipschitzWith.locallyLipschitz.comp
    B.locallyLipschitz_cartesianVelocity

/-- The advecting field of the `L⁴` realization of a solenoidal field `u` is `u + ∑ⱼ cⱼ φⱼ`, with
the capture coefficients `cⱼ = ⟨qⱼ, u⟩`. -/
theorem ballAdvectingField_solenoidalL4Embedding_ae (F : Fin 19 → DecayingCoefficients M L)
    (ρ : ℝ) (u : Vb ρ) (i : Fin 3) :
    (ballAdvectingField F ρ (solenoidalL4Embedding (ballL4Inclusion ρ) u) i : ℝ^3 → ℝ)
      =ᵐ[domainMeasure 3 (ball (0 : ℝ^3) ρ)] fun x ↦
        baseCoordCLM ((u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3)) i) x +
          ∑ j, ⟪ballCaptureCoordinates ρ j, solenoidalMassCoordinates u⟫ *
            (F j).cartesianVelocity x i := by
  rw [ballAdvectingField_apply]
  simp only [ballCapturePairing_solenoidalL4Embedding, PiLp.add_apply, WithLp.ofLp_sum,
    Finset.sum_apply, PiLp.smul_apply]
  have hJ : solenoidalL4Embedding (ballL4Inclusion ρ) u i =
      ballL4Inclusion ρ ((u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3)) i) := rfl
  rw [hJ]
  filter_upwards [Lp.coeFn_add (ballL4Inclusion ρ ((u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3)) i))
      (∑ j, ⟪ballCaptureCoordinates ρ j, solenoidalMassCoordinates u⟫ •
        ballFieldCoordinates F ρ 4 j i),
    Lp.coeFn_fun_finsetSum Finset.univ fun j ↦
      ⟪ballCaptureCoordinates ρ j, solenoidalMassCoordinates u⟫ • ballFieldCoordinates F ρ 4 j i,
    ae_all_iff.mpr fun j ↦ Lp.coeFn_smul ⟪ballCaptureCoordinates ρ j, solenoidalMassCoordinates u⟫
      (ballFieldCoordinates F ρ 4 j i),
    ae_all_iff.mpr fun j ↦ ballFieldCoordinates_ae F ρ 4 j i,
    h10L4Inclusion_ae (by norm_num) (by norm_num) isOpen_ball isBounded_ball
      ((u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3)) i)] with x hadd hsum hsmul hφ hJx
  rw [hadd, Pi.add_apply, hsum, ballL4Inclusion, hJx]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hsmul j, Pi.smul_apply, hφ j, smul_eq_mul]

/-- The reconstructed field `u + ∑ⱼ cⱼ φⱼ` in the mass coordinates. -/
theorem solenoidalMassCoordinates_add_sum_ae (F : Fin 19 → DecayingCoefficients M L) (ρ : ℝ)
    (u : Vb ρ) (i : Fin 3) :
    ((solenoidalMassCoordinates u + ∑ j, ⟪ballCaptureCoordinates ρ j,
        solenoidalMassCoordinates u⟫ • ballFieldCoordinates F ρ 2 j) i : ℝ^3 → ℝ)
      =ᵐ[domainMeasure 3 (ball (0 : ℝ^3) ρ)] fun x ↦
        baseCoordCLM ((u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3)) i) x +
          ∑ j, ⟪ballCaptureCoordinates ρ j, solenoidalMassCoordinates u⟫ *
            (F j).cartesianVelocity x i := by
  simp only [PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
    solenoidalMassCoordinates_apply]
  filter_upwards [Lp.coeFn_add (baseCoordCLM ((u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3)) i))
      (∑ j, ⟪ballCaptureCoordinates ρ j, solenoidalMassCoordinates u⟫ •
        ballFieldCoordinates F ρ 2 j i),
    Lp.coeFn_fun_finsetSum Finset.univ fun j ↦
      ⟪ballCaptureCoordinates ρ j, solenoidalMassCoordinates u⟫ • ballFieldCoordinates F ρ 2 j i,
    ae_all_iff.mpr fun j ↦ Lp.coeFn_smul ⟪ballCaptureCoordinates ρ j, solenoidalMassCoordinates u⟫
      (ballFieldCoordinates F ρ 2 j i),
    ae_all_iff.mpr fun j ↦ ballFieldCoordinates_ae F ρ 2 j i] with x hadd hsum hsmul hφ
  rw [hadd, Pi.add_apply, hsum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hsmul j, Pi.smul_apply, hφ j, smul_eq_mul]

/-! ### The correction on balls -/

/-- **Existence of the profile correction on balls** from the certificates (HWY Section 4.3).
For `ρ ≥ 32` there is an even axisymmetric solenoidal `u ∈ H¹₀(B(0, ρ))` with `‖u‖ ≤ r₀` and
`‖∇u‖ ≤ r₁` such that for every even axisymmetric solenoidal `v ∈ H¹₀(B(0, ρ))`

`⟨L_Ū u - L_ap u, v⟩ + ⟨(u + G u) · ∇u, v⟩ + ⟨(u + G u) · ∇(G u), v⟩ = -∫ ⟨E, v⟩`,

where `G u = ∑ⱼ λ̃ⱼ⁻¹ ⟨u, Q ψ̄ⱼ⟩ φⱼ` and `E` is the stationary residual of the frozen candidate. -/
theorem exists_ball_correction_of_certificates (F : Fin 19 → DecayingCoefficients M L)
    (hF : ∀ j, 0 < (F j).scale) (h : ProfileCertificates F) (ρ : ℝ) (hρ : 32 ≤ ρ) :
    ∃ u ∈ Nonuniqueness.evenSector ρ,
      ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3))‖ ≤ (Frozen.r0 : ℝ) ∧
      ‖ZeroBoundaryVectorSpace.gradient (u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3))‖ ≤ (Frozen.r1 : ℝ) ∧
      ∀ v ∈ Nonuniqueness.evenSector ρ,
        profileForm F hF ρ u v +
          IncompressibleFlow.l4Convection (ballL4Inclusion ρ)
            (ballAdvectingField F ρ (solenoidalL4Embedding (ballL4Inclusion ρ) u))
            (u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3)) (v : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3)) +
          ContinuousLinearMap.transportPairing
            (ballAdvectingField F ρ (solenoidalL4Embedding (ballL4Inclusion ρ) u))
            (ballCorrectionGradient F ρ (solenoidalL4Embedding (ballL4Inclusion ρ) u))
            (solenoidalL4Embedding (ballL4Inclusion ρ) v) =
          -∫ x in ball (0 : ℝ^3) ρ, ⟪frozenStationaryResidual x,
            (ZeroBoundaryVectorSpace.toLp (v : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3)) : ℝ^3 → ℝ^3) x⟫ := by
  -- the finite-rank fields as `H¹` fields of the ball
  choose φH1 hφH1 using fun j i ↦ exists_sobolev_rows_of_locallyLipschitz (p := 2)
    (locallyLipschitz_cartesianVelocity_component (F j) i) (isOpen_ball (x := (0 : ℝ^3)) (ε := ρ))
    isBounded_ball
  have hφdiv (j : Fin 19) : negativeDivergence (φH1 j) = 0 := by
    apply Lp.ext
    filter_upwards [negativeDivergence_ae (φH1 j),
      ae_all_iff.mpr fun i ↦ hφH1 j i (singleDerivIndex 3 i),
      ae_restrict_of_ae (volume.ae_ne (0 : ℝ^3)),
      Lp.coeFn_zero ℝ 2 (domainMeasure 3 (ball (0 : ℝ^3) ρ))] with x hneg hrow hx hz
    rw [hneg, hz]
    simp only [wkpCoordinateCLM_apply]
    simp only [hrow, firstOrderRows_singleDerivIndex]
    change -PDE.divergence (F j).cartesianVelocity x = 0
    rw [(F j).divergence_cartesianVelocity hx, neg_zero]
  have hφbase (j : Fin 19) (i : Fin 3) :
      (wkpBaseCoordinateCLM (φH1 j i) : ℝ^3 → ℝ) =ᵐ[domainMeasure 3 (ball (0 : ℝ^3) ρ)]
        fun x ↦ (F j).cartesianVelocity x i := by
    simpa only [wkpBaseCoordinateCLM_apply, firstOrderRows_baseIndex] using
      hφH1 j i (baseIndex 3 1)
  -- the advecting fields
  let c : (Vb ρ) → Fin 19 → ℝ := fun u j ↦
    ⟪ballCaptureCoordinates ρ j, solenoidalMassCoordinates u⟫
  let adv : (Vb ρ) → Fin 3 → H¹(ball (0 : ℝ^3) ρ) := fun u i ↦
    ((u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3)) i : H¹(ball (0 : ℝ^3) ρ)) + ∑ j, c u j • φH1 j i
  have hadv_ae (u : Vb ρ) (i : Fin 3) :
      (wkpBaseCoordinateCLM (adv u i) : ℝ^3 → ℝ) =ᵐ[domainMeasure 3 (ball (0 : ℝ^3) ρ)]
        fun x ↦ baseCoordCLM ((u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3)) i) x +
          ∑ j, c u j * (F j).cartesianVelocity x i := by
    simp only [adv, map_add, map_sum, map_smul]
    filter_upwards [Lp.coeFn_add (wkpBaseCoordinateCLM
        ((u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3)) i : H¹(ball (0 : ℝ^3) ρ)))
        (∑ j, c u j • wkpBaseCoordinateCLM (φH1 j i)),
      Lp.coeFn_fun_finsetSum Finset.univ fun j ↦ c u j • wkpBaseCoordinateCLM (φH1 j i),
      ae_all_iff.mpr fun j ↦ Lp.coeFn_smul (c u j) (wkpBaseCoordinateCLM (φH1 j i)),
      ae_all_iff.mpr fun j ↦ hφbase j i] with x hadd hsum hsmul hφ
    rw [hadd, Pi.add_apply, hsum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsmul j, Pi.smul_apply, hφ j, smul_eq_mul]
  have hadv (u : Vb ρ) : negativeDivergence (adv u) = 0 := by
    have hu : negativeDivergence
        (fun i ↦ ((u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3)) i : H¹(ball (0 : ℝ^3) ρ))) = 0 := by
      change -(∑ i, derivCoordCLM i ((u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3)) i)) = 0
      rw [← ZeroBoundaryVectorSpace.divergence_apply]
      simpa only [neg_zero] using congrArg Neg.neg
        (show ZeroBoundaryVectorSpace.divergence (u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3)) = 0 from
          u.property)
    have hsplit : negativeDivergence (adv u) = negativeDivergence
        (fun i ↦ ((u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3)) i : H¹(ball (0 : ℝ^3) ρ))) +
          ∑ j, c u j • negativeDivergence (φH1 j) := by
      simp only [adv, negativeDivergence, map_add, map_sum, map_smul, Finset.sum_add_distrib,
        neg_add, Finset.smul_sum, smul_neg, Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
    rw [hsplit, hu, zero_add]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hφdiv j, smul_zero]
  -- the bounds of the finite-rank fields on the ball
  obtain ⟨A, hA, hAsum⟩ := h.even_operator
  have hoperator : ∑ j, ‖ContinuousLinearMap.l2MatrixTransport (ballFieldGradient F ρ ∞ j)‖ ^ 2 ≤
      (Frozen.operatorNorm : ℝ) ^ 2 :=
    le_trans (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _)
      (norm_l2MatrixTransport_ballFieldGradient_le F ρ j (hA j)) 2) hAsum
  have hinteraction : ∑ i, ∑ j, ‖ContinuousLinearMap.l2MatrixTransport
      (ballFieldGradient F ρ ∞ j) (ballFieldCoordinates F ρ 2 i)‖ ^ 2 ≤
        (Frozen.interactionNorm : ℝ) ^ 2 :=
    le_trans (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      norm_sq_l2MatrixTransport_ballFieldCoordinates_le F hF ρ i j) h.even_interaction
  have := h.even_capture
  obtain ⟨u, hu, h₀, h₁, heq⟩ := exists_solenoidal_transport_correction_of_finiteRank_on
    (Nonuniqueness.evenSector ρ) (Nonuniqueness.evenSector_isClosed ρ) (ballL4Inclusion ρ)
    (h10L4Inclusion_ae (by norm_num) (by norm_num) isOpen_ball isBounded_ball)
    (h10L4Inclusion_injective (by norm_num) (by norm_num) isOpen_ball isBounded_ball)
    (h10L4Inclusion_isCompactOperator (by norm_num) (by norm_num) isOpen_ball isBounded_ball)
    (profileForm F hF ρ) (ballAdvectingField F ρ) (ballCorrectionGradient F ρ) adv
    (fun u _ i ↦ (ballAdvectingField_solenoidalL4Embedding_ae F ρ u i).trans (hadv_ae u i).symm)
    (fun u _ ↦ hadv u) (ballCaptureCoordinates ρ) (ballFieldCoordinates F ρ 2)
    (ballFieldGradient F ρ 2) (ballFieldGradient F ρ ∞)
    (fun u _ i ↦ (ballAdvectingField_solenoidalL4Embedding_ae F ρ u i).trans
      (solenoidalMassCoordinates_add_sum_ae F ρ u i).symm)
    (fun u _ ↦ by
      rw [ballCorrectionGradient_apply]
      simp only [ballCapturePairing_solenoidalL4Embedding])
    (fun j ki ↦ (ballFieldGradient_ae F ρ 2 j ki).trans (ballFieldGradient_ae F ρ ∞ j ki).symm)
    (ballResidualLoad ρ) (a := Frozen.massCoercivity) (b := Frozen.gradientCoercivity)
    (r₀ := Frozen.r0) (r₁ := Frozen.r1) (ε := Frozen.epsU) (g := Frozen.gram)
    (A := Frozen.operatorNorm) (I := Frozen.interactionNorm)
    (by norm_num [Frozen.massCoercivity]) (by norm_num [Frozen.gradientCoercivity])
    (by norm_num [Frozen.r0]) (by norm_num [Frozen.r1]) (by norm_num [Frozen.gram])
    (by norm_num [Frozen.operatorNorm]) (by norm_num [Frozen.interactionNorm])
    (dotProduct_gram_ballCaptureCoordinates_le ρ) hoperator hinteraction
    (fun u hu ↦ profileForm_coercive F hF h hρ u hu)
    (fun v _ ↦ by
      rw [ballResidualLoad_apply, abs_neg]
      exact abs_integral_inner_frozenStationaryResidual_le_of_lintegral
        (lintegral_sq_frozenStationaryResidual_le_of_energy h.residual_energy) _)
    Frozen.budget Frozen.gradient_budget
  refine ⟨u, hu, h₀, h₁, fun v hv ↦ ?_⟩
  rw [← ballResidualLoad_apply]
  exact heq v hv

end NavierStokes.Nonuniqueness
