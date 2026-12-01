/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Profile.ProfilePerturbation
public import NavierStokes.Nonuniqueness.ProfilePerturbation
import NavierStokes.Nonuniqueness.Profile.WeakResidual
import NavierStokes.Nonuniqueness.Profile.CandidateSymmetry
import NavierStokes.Nonuniqueness.Profile.ResidualNodes
import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenMapNorms
import PDE.Spaces.Sobolev.Calculus.Product.MatrixPairing

/-!
# Proposition 1 along the paper's route, for the candidate of level 8

## Motivation

`Profile.exists_profilePerturbation` proves Proposition 1 of Hou, Wang and Yang for all data that
satisfy a list of hypotheses. Can the list be met? And does the paper's weighted energy ball give an
exact profile for the candidate that the existing proof of this level already certifies?

## The idea

The existing proof has, for the March 2026 candidate `Ū` and its nineteen even finite-rank
fields, every object of the bounded-domain problems (4.27) and every certificate, with a box of
two radii as the invariant set. The same objects fill the structure `Profile.BallProblems`, and
the same certificates give the hypotheses of `Profile.exists_profilePerturbation`: the coercivity of
the profile form is (4.23) with `a = 0.04251` and `b = 0.103`, the residual bound is (4.65) with
`ε_U = 1.4 × 10⁻⁶`, the Gram, operator and interaction bounds are (4.84) to (4.86), and the mass
norm of the finite-rank map is (4.79). Assumption 6 is the inequality
`a² - 4 M₃ ε_U > 0` between these numbers. So the paper's route, with the radius `R_U` of (4.35)
in the place of the box, gives Proposition 1 for this candidate with no hypothesis left.

## Main results

* `marchBallProblems` (one example: the candidate of level 8 with any even fields of positive
  scale): the data of Section 4.3.
* `exists_profilePerturbation_level` (one example): Proposition 1 as printed for the candidate of
  level 8, with `C = 2 (1 + 4.47) / 0.04251`.

## Relations

Every field of `marchBallProblems` is an object or a lemma of the existing proof
(`NavierStokes/Nonuniqueness/Correction/`, `ExactProfile.lean`); only the advecting field is
defined here, because the existing proof constructs it inside
`exists_ball_correction_of_certificates`. `exists_profilePerturbation_level` uses
`profileCertificates` and `FiniteRank.EvenMass.frozenEvenFields_norm_massCLM_le`. The existing
statement `exactProfile_spec` has the same exact profile equation with the two radii `r₀`, `r₁`.

## What stays open

The candidate here is the one of March 2026, with nineteen fields and `η₁ = 0.199`. The data
of November 2026 have their own `BallProblems` (`November.profileFields`,
`Exact/Candidates/ProfilePerturbation.lean`) and their own certificates.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set SobolevSpace SobolevSpace.GraphSpace NavierStokes.Symmetry
open NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.Ball
  NavierStokes.Nonuniqueness.FiniteRank PDE
open scoped ENNReal RealInnerProductSpace Sobolev SobolevSpace.WholeSpaceHilbert Matrix

namespace NavierStokes.Nonuniqueness.Exact.Profile

set_option linter.missingDocs true

local notation "H" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))
local notation "Vb" ρ => IncompressibleFlow.SolenoidalSpace
  (ZeroBoundaryVectorSpace.divergence (n := 3) (Ω := Metric.ball (0 : ℝ^3) ρ))

variable {N K : ℕ}

/-! ### The advecting field on a ball -/

/-- A component of a finite-rank field of level 8, as an `H¹` function on the ball. -/
def ballFieldH1 (F : Fin 19 → DecayingCoefficients N K) (ρ : ℝ) (j : Fin 19) (i : Fin 3) :
    H¹(ball (0 : ℝ^3) ρ) :=
  Classical.choose (exists_sobolev_rows_of_locallyLipschitz (p := 2)
    (locallyLipschitz_cartesianVelocity_component (F j) i)
    (isOpen_ball (x := (0 : ℝ^3)) (ε := ρ)) isBounded_ball)

/-- The rows of `ballFieldH1` are the component and its partial derivatives. -/
theorem ballFieldH1_rows (F : Fin 19 → DecayingCoefficients N K) (ρ : ℝ) (j : Fin 19)
    (i : Fin 3) (a : DerivIndex 3 1) :
    ((ballFieldH1 F ρ j i).val a : ℝ^3 → ℝ) =ᵐ[domainMeasure 3 (ball (0 : ℝ^3) ρ)]
      firstOrderRows (fun x ↦ (F j).cartesianVelocity x i)
        (fun k ↦ PDE.partialDeriv k fun x ↦ (F j).cartesianVelocity x i) a :=
  Classical.choose_spec (exists_sobolev_rows_of_locallyLipschitz (p := 2)
    (locallyLipschitz_cartesianVelocity_component (F j) i)
    (isOpen_ball (x := (0 : ℝ^3)) (ε := ρ)) isBounded_ball) a

/-- The base coordinate of `ballFieldH1` is the component of the field. -/
theorem ballFieldH1_base_ae (F : Fin 19 → DecayingCoefficients N K) (ρ : ℝ) (j : Fin 19)
    (i : Fin 3) :
    (wkpBaseCoordinateCLM (ballFieldH1 F ρ j i) : ℝ^3 → ℝ)
      =ᵐ[domainMeasure 3 (ball (0 : ℝ^3) ρ)] fun x ↦ (F j).cartesianVelocity x i := by
  simpa only [wkpBaseCoordinateCLM_apply, firstOrderRows_baseIndex] using
    ballFieldH1_rows F ρ j i (baseIndex 3 1)

/-- The finite-rank fields are divergence-free on the ball. -/
theorem negativeDivergence_ballFieldH1 (F : Fin 19 → DecayingCoefficients N K) (ρ : ℝ)
    (j : Fin 19) : negativeDivergence (ballFieldH1 F ρ j) = 0 := by
  apply Lp.ext
  filter_upwards [negativeDivergence_ae (ballFieldH1 F ρ j),
    ae_all_iff.mpr fun i ↦ ballFieldH1_rows F ρ j i (singleDerivIndex 3 i),
    ae_restrict_of_ae (volume.ae_ne (0 : ℝ^3)),
    Lp.coeFn_zero ℝ 2 (domainMeasure 3 (ball (0 : ℝ^3) ρ))] with x hneg hrow hx hz
  rw [hneg, hz]
  simp only [wkpCoordinateCLM_apply]
  simp only [hrow, firstOrderRows_singleDerivIndex]
  change -PDE.divergence (F j).cartesianVelocity x = 0
  rw [(F j).divergence_cartesianVelocity hx, neg_zero]

/-- The advecting field `u + G^U u` of the ball problem of level 8, as an `H¹` field of the
ball. -/
def ballAdvecting (F : Fin 19 → DecayingCoefficients N K) (ρ : ℝ) (u : Vb ρ) (i : Fin 3) :
    H¹(ball (0 : ℝ^3) ρ) :=
  ((u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3)) i : H¹(ball (0 : ℝ^3) ρ)) +
    ∑ j, ⟪ballCaptureCoordinates ρ j, solenoidalMassCoordinates u⟫ • ballFieldH1 F ρ j i

/-- The advecting field is `u + ∑ⱼ ⟪qⱼ, u⟫ φⱼ`. -/
theorem ballAdvecting_base_ae (F : Fin 19 → DecayingCoefficients N K) (ρ : ℝ) (u : Vb ρ)
    (i : Fin 3) :
    (wkpBaseCoordinateCLM (ballAdvecting F ρ u i) : ℝ^3 → ℝ)
      =ᵐ[domainMeasure 3 (ball (0 : ℝ^3) ρ)] fun x ↦
        baseCoordCLM ((u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3)) i) x +
          ∑ j, ⟪ballCaptureCoordinates ρ j, solenoidalMassCoordinates u⟫ *
            (F j).cartesianVelocity x i := by
  simp only [ballAdvecting, map_add, map_sum, map_smul]
  filter_upwards [Lp.coeFn_add (wkpBaseCoordinateCLM
      ((u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3)) i : H¹(ball (0 : ℝ^3) ρ)))
      (∑ j, ⟪ballCaptureCoordinates ρ j, solenoidalMassCoordinates u⟫ •
        wkpBaseCoordinateCLM (ballFieldH1 F ρ j i)),
    Lp.coeFn_fun_finsetSum Finset.univ fun j ↦
      ⟪ballCaptureCoordinates ρ j, solenoidalMassCoordinates u⟫ •
        wkpBaseCoordinateCLM (ballFieldH1 F ρ j i),
    ae_all_iff.mpr fun j ↦ Lp.coeFn_smul
      ⟪ballCaptureCoordinates ρ j, solenoidalMassCoordinates u⟫
      (wkpBaseCoordinateCLM (ballFieldH1 F ρ j i)),
    ae_all_iff.mpr fun j ↦ ballFieldH1_base_ae F ρ j i] with x hadd hsum hsmul hφ
  rw [hadd, Pi.add_apply, hsum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hsmul j, Pi.smul_apply, hφ j, smul_eq_mul]

/-- The advecting field is divergence-free, which gives the cancellation (4.28). -/
theorem negativeDivergence_ballAdvecting (F : Fin 19 → DecayingCoefficients N K) (ρ : ℝ)
    (u : Vb ρ) : negativeDivergence (ballAdvecting F ρ u) = 0 := by
  have hu : negativeDivergence
      (fun i ↦ ((u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3)) i : H¹(ball (0 : ℝ^3) ρ))) = 0 := by
    change -(∑ i, derivCoordCLM i ((u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3)) i)) = 0
    rw [← ZeroBoundaryVectorSpace.divergence_apply]
    simpa only [neg_zero] using congrArg Neg.neg
      (show ZeroBoundaryVectorSpace.divergence (u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3)) = 0 from
        u.property)
  have hsplit : negativeDivergence (ballAdvecting F ρ u) = negativeDivergence
      (fun i ↦ ((u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3)) i : H¹(ball (0 : ℝ^3) ρ))) +
        ∑ j, ⟪ballCaptureCoordinates ρ j, solenoidalMassCoordinates u⟫ •
          negativeDivergence (ballFieldH1 F ρ j) := by
    simp only [ballAdvecting, negativeDivergence, map_add, map_sum, map_smul,
      Finset.sum_add_distrib, neg_add, Finset.smul_sum, smul_neg, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
  rw [hsplit, hu, zero_add]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [negativeDivergence_ballFieldH1, smul_zero]

/-! ### The data of Section 4.3 -/

/-- The capture vectors of level 8 in whole-space coordinates are the capture vectors. -/
theorem evenCaptureCoordinates_ae (j : Fin 19) (i : Fin 3) :
    (evenCaptureCoordinates j i : ℝ^3 → ℝ) =ᵐ[volume] fun x ↦ evenCaptureVector j x i := by
  have h := Lp.restrictCoordinates_apply_ae univ (evenCaptureVector j) i
  filter_upwards [(ae_restrict_iff' MeasurableSet.univ).mp h] with x hx
  exact hx (mem_univ x)

/-- The right side of the linearized equation of a field of level 8, as a function. -/
theorem evenFieldRhsL2_ae (F : Fin 19 → DecayingCoefficients N K) (hF : ∀ j, 0 < (F j).scale)
    (j : Fin 19) : ∀ᵐ x ∂volume, evenFieldRhsL2 F hF j x =
      evenCompensatedEigenfunction j x + evenFieldResidual F j x := by
  filter_upwards [Lp.coeFn_add (evenCompensatedEigenfunctionL2 j) (evenFieldResidualL2 F hF j),
    (memLp_evenCompensatedEigenfunction j 2).coeFn_toLp,
    (memLp_two_evenFieldResidual F j (hF j)).coeFn_toLp] with x h1 h2 h3
  rw [evenFieldRhsL2, h1, Pi.add_apply, evenCompensatedEigenfunctionL2, evenFieldResidualL2,
    h2, h3]

/-- **The data of Section 4.3 for the candidate of level 8**: the March 2026 candidate `Ū`
with its stationary residual, nineteen even finite-rank fields of positive scale, the balls
`B(0, ρ)` with `ρ ≥ 32`, and the forms of the existing proof on them. -/
def marchBallProblems (F : Fin 19 → DecayingCoefficients N K) (hF : ∀ j, 0 < (F j).scale) :
    BallProblems (Fin 19) frozenCandidate.cartesianVelocity frozenStationaryResidual 32 where
  q := evenCaptureCoordinates
  Φ := fun j ↦ (F j).velocityH1 (hF j)
  f := fun j x ↦ evenCompensatedEigenfunction j x + evenFieldResidual F j x
  divergenceFree := fun j ↦ (F j).divergenceCLM_velocityH1 (hF j)
  even := fun j ↦ (F j).velocityH1_mem_evenSectorH1 (hF j)
  inverseField_eq := fun j φ hφ _ ↦ by
    rw [(F j).integral_inner_profileAdjoint frozenCandidate frozenCandidate_scale_pos (hF j)
      ((F j).representative_velocityH1_ae (hF j)) hφ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [evenFieldResidual]
    congr 1
    abel
  background := fun _ ↦ frozenVelocityCoefficient Metric.isOpen_ball Metric.isBounded_ball
  background_ae := fun _ _ i ↦ frozenVelocityCoefficient_base_ae _ _ i
  background_div := fun _ _ ↦ sum_frozenVelocityCoefficient_deriv _ _
  inclusion := ballL4Inclusion
  inclusion_ae := fun _ _ ↦ h10L4Inclusion_ae (by norm_num) (by norm_num) Metric.isOpen_ball
    Metric.isBounded_ball
  inclusion_injective := fun _ _ ↦ h10L4Inclusion_injective (by norm_num) (by norm_num)
    Metric.isOpen_ball Metric.isBounded_ball
  inclusion_compact := fun _ _ ↦ h10L4Inclusion_isCompactOperator (by norm_num) (by norm_num)
    Metric.isOpen_ball Metric.isBounded_ball
  reconstruction := ballAdvectingField F
  correctionGradient := ballCorrectionGradient F
  profileForm := Nonuniqueness.profileForm F hF
  qB := ballCaptureCoordinates
  φB := fun ρ ↦ ballFieldCoordinates F ρ 2
  fB := fun ρ j ↦ Lp.restrictCoordinates (Metric.ball (0 : ℝ^3) ρ) (evenFieldRhsL2 F hF j)
  gradB := fun ρ ↦ ballFieldGradient F ρ 2
  gradTop := fun ρ ↦ ballFieldGradient F ρ ∞
  qB_ae := fun ρ _ j i ↦ by
    filter_upwards [Lp.restrictCoordinates_apply_ae _ (evenCaptureVector j) i,
      ae_restrict_of_ae (evenCaptureCoordinates_ae j i)] with x h1 h2
    exact h1.trans h2.symm
  φB_ae := fun ρ _ j i ↦ by
    filter_upwards [ballFieldCoordinates_ae F ρ 2 j i,
      ae_restrict_of_ae ((F j).representative_velocityH1_ae (hF j))] with x h1 h2
    rw [h1, h2]
  gradB_ae := fun ρ _ j k i ↦ by
    filter_upwards [ballFieldGradient_ae F ρ 2 j (k, i),
      ae_restrict_of_ae ((F j).gradientRepresentative_velocityH1_ae (hF j) k i),
      ae_restrict_of_ae (volume.ae_ne (0 : ℝ^3))] with x h1 h2 hx
    rw [h1, h2, ← partialDeriv_apply i k ((F j).differentiableAt_cartesianVelocity hx)]
    rfl
  fB_ae := fun ρ _ j i ↦ by
    filter_upwards [Lp.restrictCoordinates_apply_ae _ (evenFieldRhsL2 F hF j) i,
      ae_restrict_of_ae (evenFieldRhsL2_ae F hF j)] with x h1 h2
    rw [h1, h2]
  gradTop_ae := fun ρ _ j ki ↦
    (ballFieldGradient_ae F ρ 2 j ki).trans (ballFieldGradient_ae F ρ ∞ j ki).symm
  reconstruction_ae := fun ρ _ u _ i ↦
    (ballAdvectingField_solenoidalL4Embedding_ae F ρ u i).trans
      (solenoidalMassCoordinates_add_sum_ae F ρ u i).symm
  correctionGradient_eq := fun ρ _ u _ ↦ by
    rw [ballCorrectionGradient_apply]
    simp only [ballCapturePairing_solenoidalL4Embedding]
  profileForm_eq := fun ρ _ u v ↦ by
    rw [profileForm_apply_eq_ballPairing]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_ballCaptureCoordinates_eq_ballPairing, Lp.inner_restrictCoordinates,
      euclideanTupleIsometry_solenoidalMassCoordinates, ← ballPairing_apply, evenFieldRhsL2]
  advecting := ballAdvecting F
  advecting_ae := fun ρ _ u _ i ↦
    (ballAdvectingField_solenoidalL4Embedding_ae F ρ u i).trans
      (ballAdvecting_base_ae F ρ u i).symm
  advecting_div := fun ρ _ u _ ↦ negativeDivergence_ballAdvecting F ρ u
  load := ballResidualLoad
  load_eq := fun ρ _ v ↦ ballResidualLoad_apply ρ v

/-! ### Proposition 1 for the candidate -/

/-- The candidate of level 8 satisfies its profile equation weakly, with its stationary
residual: the first equation of Assumption 1 in the form `WeakProfileResidual`. -/
theorem weakProfileResidual_march :
    WeakProfileResidual frozenCandidate.cartesianVelocity frozenStationaryResidual := by
  have hc : Continuous frozenCandidate.cartesianVelocity :=
    frozenCandidate.locallyLipschitz_cartesianVelocity.continuous
  intro φ hφ
  refine ⟨?_, frozenCandidate.integral_weakProfileDensity_cartesianVelocity
    frozenCandidate_scale_pos hφ⟩
  have h := Symmetry.integrable_jetDensity (Symmetry.isLocallyIntegrableJet_profile
    hc.aestronglyMeasurable ((continuous_norm.comp hc).pow 2).locallyIntegrable) hφ.1 hφ.2.1
  exact h.congr (Filter.Eventually.of_forall fun x ↦
    (Symmetry.weakProfileDensity_eq_jetDensity frozenCandidate.cartesianVelocity φ x).symm)

/-- **Proposition 1 as printed, for the candidate of level 8** (one example). There is a
divergence-free `U ∈ H¹(ℝ³)³` that satisfies (1.16) for the March 2026 candidate `Ū` and its
stationary residual `E_U`, with

`‖U‖_{L²} ≤ 2 (1 + 4.47) / 0.04251 · ε_U`,  `ε_U = 1.4 × 10⁻⁶`.

The proof is `Profile.exists_profilePerturbation`, the paper's route with the weighted energy ball
of radius `R_U` (4.35). Its hypotheses are the certificates of the existing proof: (4.23) is the
coercivity of the profile form, (4.65) the residual energy, (4.84) to (4.86) the Gram,
operator and interaction bounds of the nineteen even fields, (4.79) the mass norm of the
finite-rank map, and Assumption 6 is `a² - 4 M₃ ε_U > 0` for these numbers. -/
theorem exists_profilePerturbation_level :
    ∃ U : H, ProfilePerturbation frozenCandidate.cartesianVelocity frozenStationaryResidual
      (Frozen.epsU : ℝ) (2 * (1 + (Frozen.mapNorm : ℝ)) / (Frozen.massCoercivity : ℝ)) U := by
  have hc : Continuous frozenCandidate.cartesianVelocity :=
    frozenCandidate.locallyLipschitz_cartesianVelocity.continuous
  have hcert := profileCertificates
  -- Assumption 6 for the constants of level 8.
  have hM3 : M3 (Frozen.gram : ℝ) Frozen.operatorNorm Frozen.interactionNorm ≤
      (Frozen.sqrtGram : ℝ) * Frozen.operatorNorm + Frozen.gram * Frozen.interactionNorm := by
    unfold M3
    have := Frozen.sqrt_gram_le
    have hA : (0 : ℝ) ≤ Frozen.operatorNorm := by norm_num [Frozen.operatorNorm]
    nlinarith
  have h6 : ProfileBoundedMapping (1 / 4 - (Frozen.massCoercivity : ℝ))
      (1 - (Frozen.gradientCoercivity : ℝ))
      0 (M3 (Frozen.gram : ℝ) Frozen.operatorNorm Frozen.interactionNorm) (Frozen.epsU : ℝ)
      (Frozen.massCoercivity : ℝ) (Frozen.gradientCoercivity : ℝ) := by
    refine ⟨by norm_num [Frozen.massCoercivity], by norm_num [Frozen.gradientCoercivity],
      by norm_num, by norm_num, ?_⟩
    unfold M4
    have hε : (0 : ℝ) ≤ Frozen.epsU := by norm_num [Frozen.epsU]
    have hnum : (0 : ℝ) < (Frozen.massCoercivity : ℝ) ^ 2 - 4 * ((Frozen.sqrtGram : ℝ) *
        Frozen.operatorNorm + Frozen.gram * Frozen.interactionNorm) * Frozen.epsU := by
      norm_num [Frozen.massCoercivity, Frozen.sqrtGram, Frozen.operatorNorm, Frozen.gram,
        Frozen.interactionNorm, Frozen.epsU]
    nlinarith
  obtain ⟨A, hA, hAsum⟩ := hcert.even_operator
  refine exists_profilePerturbation (marchBallProblems frozenEvenFields frozenEvenFields_scale_pos)
    frozenCandidate.isEvenAxisymmetric_cartesianVelocity hc.aestronglyMeasurable
    ((continuous_norm.comp hc).pow 2).locallyIntegrable weakProfileResidual_march h6
    (by norm_num [Frozen.epsU]) (by norm_num [Frozen.gram]) (by norm_num [Frozen.operatorNorm])
    (by norm_num [Frozen.interactionNorm]) ?_ ?_ ?_ ?_ ?_ (by norm_num [Frozen.mapNorm]) ?_
  · -- (4.23): the coercivity of the profile form of level 8.
    intro ρ hρ u hu
    have h := profileForm_coercive frozenEvenFields frozenEvenFields_scale_pos hcert hρ u hu
    refine le_trans (le_of_eq ?_) h
    ring
  · -- (4.65): the residual energy.
    intro ρ _ v _
    change |ballResidualLoad ρ v| ≤ _
    rw [ballResidualLoad_apply, abs_neg]
    exact abs_integral_inner_frozenStationaryResidual_le_of_lintegral
      (lintegral_sq_frozenStationaryResidual_le_of_energy hcert.residual_energy) _
  · -- (4.84): the Gram bound of the capture vectors.
    exact fun ρ _ ↦ dotProduct_gram_ballCaptureCoordinates_le hcert.even_capture ρ
  · -- (4.86): the operator bound of the gradients.
    exact fun ρ _ ↦ le_trans (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _)
      (norm_l2MatrixTransport_ballFieldGradient_le frozenEvenFields ρ j (hA j)) 2) hAsum
  · -- (4.85): the interaction bound.
    exact fun ρ _ ↦ le_trans (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      norm_sq_l2MatrixTransport_ballFieldCoordinates_le frozenEvenFields
        frozenEvenFields_scale_pos ρ i j) hcert.even_interaction
  · -- (4.79): the mass norm of the finite-rank map.
    intro w
    change ‖Stationary.massCLM (finiteRankCorrection evenCaptureCoordinates
      (fun j ↦ (frozenEvenFields j).velocityH1 (frozenEvenFields_scale_pos j)) w)‖ ≤ _
    rw [finiteRankCorrection_apply]
    exact EvenMass.frozenEvenFields_norm_massCLM_le (Stationary.massCLM w)

end NavierStokes.Nonuniqueness.Exact.Profile
