/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.MeasureTheory.Lp.RestrictedCoordinates
public import PDE.Fluid.NavierStokes.FiniteRankCorrection
public import NavierStokes.Nonuniqueness.Correction.FrozenCoefficients
public import PDE.Spaces.Sobolev.Compactness.RellichKondrachov.Subcritical.ZeroTraceL4

/-!
# The profile correction problem on balls

On the ball `B(0, ρ)` the correction `U₁` of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.3)
solves, against solenoidal test fields `v` with zero boundary values,

`⟨L_Ū U₁ - L_ap U₁, v⟩ + ⟨(U₁ + G U₁) · ∇U₁, v⟩ + ⟨(U₁ + G U₁) · ∇(G U₁), v⟩ = -⟨E, v⟩`,

where `E` is the stationary residual of the frozen candidate `Ū`,
`G U₁ = ∑ⱼ λ̃ⱼ⁻¹ ⟨U₁, Q ψ̄ⱼ⟩ φⱼ` is the finite-rank correction (4.26), and
`-L_ap U₁ = ∑ⱼ λ̃ⱼ⁻¹ ⟨U₁, Q ψ̄ⱼ⟩ (Q ψ̄ⱼ + r̃ⱼ)` (4.22). The objects of this equation, in the form
taken by `exists_solenoidal_transport_correction_of_finiteRank_on`, are:

* `ballL4Inclusion ρ`, the compact inclusion `H¹₀(B(0, ρ)) → L⁴`;
* `profileForm F hF ρ`, the bilinear form
  `⟨L_Ū u, v⟩ + ∑ⱼ λ̃ⱼ⁻¹ ⟨u, Q ψ̄ⱼ⟩ ⟨Q ψ̄ⱼ + r̃ⱼ, v⟩`, with `⟨L_Ū u, v⟩` the principal similarity
  form without compensation;
* `ballAdvectingField F ρ`, the map `w ↦ w + ∑ⱼ ⟨qⱼ, w⟩ φⱼ` on `L⁴` fields, which sends the `L⁴`
  realization of `U₁` to `U₁ + G U₁`, and `ballCorrectionGradient F ρ`, the map
  `w ↦ ∑ⱼ ⟨qⱼ, w⟩ ∇φⱼ`, which sends it to `∇(G U₁)`; here `qⱼ = λ̃ⱼ⁻¹ Q ψ̄ⱼ`;
* `ballResidualLoad ρ`, the load `v ↦ -∫ ⟨E, v⟩`.

The finite-rank fields enter through their scalar coordinates on the ball,
`ballFieldCoordinates` and `ballFieldGradient`, in any exponent; they are bounded there.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3).
  Section 4.3: equations (4.22), (4.26) and (4.27).
-/

@[expose] public noncomputable section

open MeasureTheory Metric SobolevSpace SobolevSpace.GraphSpace
open NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.Ball
  NavierStokes.Nonuniqueness.FiniteRank
open scoped ENNReal Sobolev RealInnerProductSpace

namespace NavierStokes.Nonuniqueness

set_option linter.missingDocs true

local notation "Vb" ρ => IncompressibleFlow.SolenoidalSpace
  (ZeroBoundaryVectorSpace.divergence (n := 3) (Ω := Metric.ball (0 : ℝ^3) ρ))

variable {M L : ℕ}

/-- The compact inclusion `H¹₀(B(0, ρ)) → L⁴(B(0, ρ))`. -/
def ballL4Inclusion (ρ : ℝ) : H¹₀(ball (0 : ℝ^3) ρ) →L[ℝ] DerivLp 3 4 (ball (0 : ℝ^3) ρ) :=
  h10L4Inclusion (by norm_num) (by norm_num) isOpen_ball isBounded_ball

/-- The ball has finite Lebesgue measure. -/
theorem isFiniteMeasure_domainMeasure_ball (ρ : ℝ) :
    IsFiniteMeasure (domainMeasure 3 (ball (0 : ℝ^3) ρ)) :=
  isFiniteMeasure_domainMeasure_of_isBounded isBounded_ball

/-- A measurable function bounded on the ball belongs to every `Lᵖ` of the ball. -/
theorem memLp_ball_of_bound {ρ : ℝ} {f : ℝ^3 → ℝ} (hf : AEStronglyMeasurable f volume) {C : ℝ}
    (hC : ∀ x : ℝ^3, ‖x‖ < ρ → ‖f x‖ ≤ C) (p : ℝ≥0∞) :
    MemLp f p (domainMeasure 3 (ball (0 : ℝ^3) ρ)) := by
  have := isFiniteMeasure_domainMeasure_ball ρ
  refine MemLp.of_bound hf.restrict C ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  exact hC x (by simpa only [mem_ball, dist_zero_right] using hx)

/-- The components of a finite-rank field belong to every `Lᵖ` of the ball. -/
theorem memLp_ball_cartesianVelocity_component (B : DecayingCoefficients M L) (ρ : ℝ)
    (p : ℝ≥0∞) (i : Fin 3) :
    MemLp (fun x ↦ B.cartesianVelocity x i) p (domainMeasure 3 (ball (0 : ℝ^3) ρ)) := by
  obtain ⟨C, -, hC⟩ := B.exists_bound_cartesianVelocity
  exact memLp_ball_of_bound ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
    B.continuous_cartesianVelocity).aestronglyMeasurable
    (fun x _ ↦ (PiLp.norm_apply_le _ i).trans (hC x)) p

/-- The derivative entries of a finite-rank field belong to every `Lᵖ` of the ball. -/
theorem memLp_ball_fderiv_cartesianVelocity (B : DecayingCoefficients M L) (ρ : ℝ)
    (p : ℝ≥0∞) (k i : Fin 3) :
    MemLp (fun x ↦ fderiv ℝ B.cartesianVelocity x (EuclideanSpace.single i 1) k) p
      (domainMeasure 3 (ball (0 : ℝ^3) ρ)) := by
  obtain ⟨K, hK⟩ := B.exists_bound_fderiv_cartesianVelocity ρ
  refine memLp_ball_of_bound ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable.comp
    (measurable_fderiv_apply_const ℝ _ _)).aestronglyMeasurable (C := K) (fun x hx ↦ ?_) p
  calc ‖fderiv ℝ B.cartesianVelocity x (EuclideanSpace.single i 1) k‖
      ≤ ‖fderiv ℝ B.cartesianVelocity x (EuclideanSpace.single i 1)‖ := PiLp.norm_apply_le _ k
    _ ≤ ‖fderiv ℝ B.cartesianVelocity x‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ K := by simpa only [PiLp.norm_single, norm_one, mul_one] using hK x hx.le

/-- The scalar `Lᵖ` coordinates on the ball of the finite-rank field `φⱼ`. -/
def ballFieldCoordinates (F : Fin 19 → DecayingCoefficients M L) (ρ : ℝ) (p : ℝ≥0∞)
    (j : Fin 19) : PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 p (ball (0 : ℝ^3) ρ)) :=
  WithLp.toLp 2 fun i ↦
    (memLp_ball_cartesianVelocity_component (F j) ρ p i).toLp fun x ↦ (F j).cartesianVelocity x i

/-- The coordinates represent the components of the field. -/
theorem ballFieldCoordinates_ae (F : Fin 19 → DecayingCoefficients M L) (ρ : ℝ) (p : ℝ≥0∞)
    (j : Fin 19) (i : Fin 3) :
    (ballFieldCoordinates F ρ p j i : ℝ^3 → ℝ) =ᵐ[domainMeasure 3 (ball (0 : ℝ^3) ρ)]
      fun x ↦ (F j).cartesianVelocity x i :=
  (memLp_ball_cartesianVelocity_component (F j) ρ p i).coeFn_toLp

/-- The scalar `Lᵖ` coordinates on the ball of the derivative matrix of `φⱼ`: the entry
`(k, i)` is `∂ᵢ φⱼₖ`. -/
def ballFieldGradient (F : Fin 19 → DecayingCoefficients M L) (ρ : ℝ) (p : ℝ≥0∞)
    (j : Fin 19) :
    PiLp 2 (fun _ : Fin 3 × Fin 3 ↦ DerivLp 3 p (ball (0 : ℝ^3) ρ)) :=
  WithLp.toLp 2 fun ki ↦ (memLp_ball_fderiv_cartesianVelocity (F j) ρ p ki.1 ki.2).toLp
    fun x ↦ fderiv ℝ (F j).cartesianVelocity x (EuclideanSpace.single ki.2 1) ki.1

/-- The gradient coordinates represent the derivative entries. -/
theorem ballFieldGradient_ae (F : Fin 19 → DecayingCoefficients M L) (ρ : ℝ) (p : ℝ≥0∞)
    (j : Fin 19) (ki : Fin 3 × Fin 3) :
    (ballFieldGradient F ρ p j ki : ℝ^3 → ℝ) =ᵐ[domainMeasure 3 (ball (0 : ℝ^3) ρ)]
      fun x ↦ fderiv ℝ (F j).cartesianVelocity x (EuclideanSpace.single ki.2 1) ki.1 :=
  (memLp_ball_fderiv_cartesianVelocity (F j) ρ p ki.1 ki.2).coeFn_toLp

/-- The scalar `L²` coordinates on the ball of the capture vector `qⱼ = λ̃ⱼ⁻¹ Q ψ̄ⱼ`. -/
def ballCaptureCoordinates (ρ : ℝ) (j : Fin 19) :
    PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 (ball (0 : ℝ^3) ρ)) :=
  Lp.restrictCoordinates (ball (0 : ℝ^3) ρ) (evenCaptureVector j)

/-- The pairing `w ↦ ⟨qⱼ, w⟩` on `L⁴` fields of the ball. -/
def ballCapturePairing (ρ : ℝ) (j : Fin 19) :
    PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 4 (ball (0 : ℝ^3) ρ)) →L[ℝ] ℝ :=
  haveI := isFiniteMeasure_domainMeasure_ball ρ
  (innerSL ℝ (ballCaptureCoordinates ρ j)).comp
    (Lp.piLpExponentInclusion (by norm_num : (2 : ℝ≥0∞) ≤ 4) (Fin 3))

/-- The mass coordinates of a solenoidal field assemble to its `L²` class. -/
theorem euclideanTupleIsometry_solenoidalMassCoordinates (ρ : ℝ) (u : Vb ρ) :
    Lp.euclideanTupleIsometry (solenoidalMassCoordinates u) =
      ZeroBoundaryVectorSpace.toLp (u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3)) :=
  rfl

/-- The `L⁴` realization of a solenoidal field has the mass coordinates in `L²`. -/
theorem piLpExponentInclusion_solenoidalL4Embedding (ρ : ℝ) (u : Vb ρ) :
    haveI := isFiniteMeasure_domainMeasure_ball ρ
    Lp.piLpExponentInclusion (by norm_num : (2 : ℝ≥0∞) ≤ 4) (Fin 3)
      (solenoidalL4Embedding (ballL4Inclusion ρ) u) = solenoidalMassCoordinates u := by
  have := isFiniteMeasure_domainMeasure_ball ρ
  refine PiLp.ext fun i ↦ Lp.ext ?_
  filter_upwards [Lp.piLpExponentInclusion_apply_ae (by norm_num : (2 : ℝ≥0∞) ≤ 4)
    (solenoidalL4Embedding (ballL4Inclusion ρ) u) i,
    h10L4Inclusion_ae (by norm_num) (by norm_num) isOpen_ball isBounded_ball
      ((u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3)) i)] with x hx hJ
  rw [hx]
  exact hJ

/-- On the `L⁴` realization of a solenoidal field the capture pairing is the pairing of the
mass coordinates. -/
theorem ballCapturePairing_solenoidalL4Embedding (ρ : ℝ) (j : Fin 19) (u : Vb ρ) :
    ballCapturePairing ρ j (solenoidalL4Embedding (ballL4Inclusion ρ) u) =
      ⟪ballCaptureCoordinates ρ j, solenoidalMassCoordinates u⟫ := by
  have h := piLpExponentInclusion_solenoidalL4Embedding ρ u
  simp only [ballCapturePairing, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  rw [h]

/-- The capture pairing of the mass coordinates is `λ̃ⱼ⁻¹ ∫ ⟨u, Q ψ̄ⱼ⟩` over the ball. -/
theorem inner_ballCaptureCoordinates_solenoidalMassCoordinates (ρ : ℝ) (j : Fin 19)
    (u : Vb ρ) :
    ⟪ballCaptureCoordinates ρ j, solenoidalMassCoordinates u⟫ =
      (evenCaptureEigenvalue j)⁻¹ * ∫ x in ball (0 : ℝ^3) ρ,
        ⟪(ZeroBoundaryVectorSpace.toLp (u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3)) : ℝ^3 → ℝ^3) x,
          evenCompensatedEigenfunction j x⟫ := by
  rw [ballCaptureCoordinates, Lp.inner_restrictCoordinates,
    euclideanTupleIsometry_solenoidalMassCoordinates, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (evenCaptureVector_ae j)] with x hx
  rw [hx, real_inner_smul_left, real_inner_comm]

/-- The map `w ↦ w + ∑ⱼ ⟨qⱼ, w⟩ φⱼ` on `L⁴` fields of the ball; it sends the realization of the
correction `U₁` to the advecting field `U₁ + G U₁`. -/
def ballAdvectingField (F : Fin 19 → DecayingCoefficients M L) (ρ : ℝ) :
    PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 4 (ball (0 : ℝ^3) ρ)) →L[ℝ]
      PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 4 (ball (0 : ℝ^3) ρ)) :=
  ContinuousLinearMap.id ℝ _ +
    ∑ j, (ballCapturePairing ρ j).smulRight (ballFieldCoordinates F ρ 4 j)

/-- Evaluation of the advecting field. -/
theorem ballAdvectingField_apply (F : Fin 19 → DecayingCoefficients M L) (ρ : ℝ)
    (w : PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 4 (ball (0 : ℝ^3) ρ))) :
    ballAdvectingField F ρ w =
      w + ∑ j, ballCapturePairing ρ j w • ballFieldCoordinates F ρ 4 j := by
  simp only [ballAdvectingField, add_apply, ContinuousLinearMap.id_apply,
    sum_apply, ContinuousLinearMap.smulRight_apply]

/-- The map `w ↦ ∑ⱼ ⟨qⱼ, w⟩ ∇φⱼ` from `L⁴` fields of the ball to `L²` matrices; it sends the
realization of the correction `U₁` to `∇(G U₁)`. -/
def ballCorrectionGradient (F : Fin 19 → DecayingCoefficients M L) (ρ : ℝ) :
    PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 4 (ball (0 : ℝ^3) ρ)) →L[ℝ]
      PiLp 2 (fun _ : Fin 3 × Fin 3 ↦ DerivLp 3 2 (ball (0 : ℝ^3) ρ)) :=
  ∑ j, (ballCapturePairing ρ j).smulRight (ballFieldGradient F ρ 2 j)

/-- Evaluation of the correction gradient. -/
theorem ballCorrectionGradient_apply (F : Fin 19 → DecayingCoefficients M L) (ρ : ℝ)
    (w : PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 4 (ball (0 : ℝ^3) ρ))) :
    ballCorrectionGradient F ρ w = ∑ j, ballCapturePairing ρ j w • ballFieldGradient F ρ 2 j := by
  simp only [ballCorrectionGradient, sum_apply, ContinuousLinearMap.smulRight_apply]

/-- The pairing `v ↦ ∫_{B(0,ρ)} ⟨f, v⟩` of a whole-space `L²` field with the solenoidal fields of
the ball. -/
def ballPairing (ρ : ℝ) (f : Lp (ℝ^3) 2 (volume : Measure (ℝ^3))) : StrongDual ℝ (Vb ρ) :=
  (innerSL ℝ (LpToLpRestrictCLM (ℝ^3) (ℝ^3) ℝ volume 2 (ball (0 : ℝ^3) ρ) f)).comp
    ((ZeroBoundaryVectorSpace.toLp (n := 3) (m := 3) (Ω := ball (0 : ℝ^3) ρ)).comp
      (ZeroBoundaryVectorSpace.divergence (n := 3) (Ω := ball (0 : ℝ^3) ρ)).ker.subtypeL)

/-- The pairing with a solenoidal field is the integral over the ball. -/
theorem ballPairing_apply (ρ : ℝ) (f : Lp (ℝ^3) 2 (volume : Measure (ℝ^3))) (v : Vb ρ) :
    ballPairing ρ f v = ∫ x in ball (0 : ℝ^3) ρ,
      ⟪f x, (ZeroBoundaryVectorSpace.toLp (v : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3)) : ℝ^3 → ℝ^3) x⟫ := by
  simp only [ballPairing, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    Submodule.subtypeL_apply]
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [LpToLpRestrictCLM_coeFn ℝ (ball (0 : ℝ^3) ρ) f] with x hx
  rw [hx]

/-- The compensated eigenfunction `Q ψ̄ⱼ` as a whole-space `L²` class. -/
def evenCompensatedEigenfunctionL2 (j : Fin 19) : Lp (ℝ^3) 2 (volume : Measure (ℝ^3)) :=
  (memLp_evenCompensatedEigenfunction j 2).toLp (evenCompensatedEigenfunction j)

/-- The residual `r̃ⱼ` of a finite-rank field of positive scale as a whole-space `L²` class. -/
def evenFieldResidualL2 (F : Fin 19 → DecayingCoefficients M L) (hF : ∀ j, 0 < (F j).scale)
    (j : Fin 19) : Lp (ℝ^3) 2 (volume : Measure (ℝ^3)) :=
  (memLp_two_evenFieldResidual F j (hF j)).toLp (evenFieldResidual F j)

/-- The profile form on the ball:
`⟨L_Ū u, v⟩ + ∑ⱼ λ̃ⱼ⁻¹ ⟨u, Q ψ̄ⱼ⟩ ⟨Q ψ̄ⱼ + r̃ⱼ, v⟩`, with `⟨L_Ū u, v⟩` the principal similarity form
of the frozen candidate without compensation. The finite-rank term is `-⟨L_ap u, v⟩` of HWY
(4.14). -/
def profileForm (F : Fin 19 → DecayingCoefficients M L) (hF : ∀ j, 0 < (F j).scale) (ρ : ℝ) :
    (Vb ρ) →L[ℝ] StrongDual ℝ (Vb ρ) :=
  (similarityPrincipalForm isOpen_ball isBounded_ball
      (frozenVelocityCoefficient isOpen_ball isBounded_ball) 0).bilinearComp
      (ZeroBoundaryVectorSpace.divergence (n := 3) (Ω := ball (0 : ℝ^3) ρ)).ker.subtypeL
      (ZeroBoundaryVectorSpace.divergence (n := 3) (Ω := ball (0 : ℝ^3) ρ)).ker.subtypeL +
    ∑ j, ((evenCaptureEigenvalue j)⁻¹ •
      ballPairing ρ (evenCompensatedEigenfunctionL2 j)).smulRight
        (ballPairing ρ (evenCompensatedEigenfunctionL2 j + evenFieldResidualL2 F hF j))

/-- Evaluation of the profile form through the ball pairings. -/
theorem profileForm_apply_eq_ballPairing (F : Fin 19 → DecayingCoefficients M L)
    (hF : ∀ j, 0 < (F j).scale) (ρ : ℝ) (u v : Vb ρ) :
    profileForm F hF ρ u v =
      similarityPrincipalForm isOpen_ball isBounded_ball
          (frozenVelocityCoefficient isOpen_ball isBounded_ball) 0
          (u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3)) (v : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3)) +
        ∑ j, (evenCaptureEigenvalue j)⁻¹ *
          ballPairing ρ (evenCompensatedEigenfunctionL2 j) u *
          ballPairing ρ (evenCompensatedEigenfunctionL2 j + evenFieldResidualL2 F hF j) v := by
  have h : profileForm F hF ρ u v =
      similarityPrincipalForm isOpen_ball isBounded_ball
          (frozenVelocityCoefficient isOpen_ball isBounded_ball) 0
          (u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3)) (v : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3)) +
        (∑ j, ((evenCaptureEigenvalue j)⁻¹ •
          ballPairing ρ (evenCompensatedEigenfunctionL2 j)).smulRight
            (ballPairing ρ (evenCompensatedEigenfunctionL2 j + evenFieldResidualL2 F hF j))) u v :=
    rfl
  rw [h, sum_apply, sum_apply]
  congr 1

/-- The pairing with `Q ψ̄ⱼ` is the integral of `⟨u, Q ψ̄ⱼ⟩` over the ball. -/
theorem ballPairing_evenCompensatedEigenfunctionL2 (ρ : ℝ) (j : Fin 19) (u : Vb ρ) :
    ballPairing ρ (evenCompensatedEigenfunctionL2 j) u = ∫ x in ball (0 : ℝ^3) ρ,
      ⟪(ZeroBoundaryVectorSpace.toLp (u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3)) : ℝ^3 → ℝ^3) x,
        evenCompensatedEigenfunction j x⟫ := by
  rw [ballPairing_apply]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (memLp_evenCompensatedEigenfunction j 2).coeFn_toLp]
    with x hx
  rw [evenCompensatedEigenfunctionL2, hx, real_inner_comm]

/-- The stationary residual of the frozen candidate as a whole-space `L²` class. -/
def frozenStationaryResidualL2 : Lp (ℝ^3) 2 (volume : Measure (ℝ^3)) :=
  memLp_two_frozenStationaryResidual.toLp frozenStationaryResidual

/-- The load `v ↦ -∫ ⟨E, v⟩` of the stationary residual `E` on the solenoidal fields of the
ball. -/
def ballResidualLoad (ρ : ℝ) : StrongDual ℝ (Vb ρ) :=
  -ballPairing ρ frozenStationaryResidualL2

/-- Evaluation of the residual load. -/
theorem ballResidualLoad_apply (ρ : ℝ) (v : Vb ρ) :
    ballResidualLoad ρ v = -∫ x in ball (0 : ℝ^3) ρ, ⟪frozenStationaryResidual x,
      (ZeroBoundaryVectorSpace.toLp (v : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3)) : ℝ^3 → ℝ^3) x⟫ := by
  rw [ballResidualLoad, neg_apply, ballPairing_apply]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae memLp_two_frozenStationaryResidual.coeFn_toLp] with x hx
  rw [frozenStationaryResidualL2, hx]

end NavierStokes.Nonuniqueness
