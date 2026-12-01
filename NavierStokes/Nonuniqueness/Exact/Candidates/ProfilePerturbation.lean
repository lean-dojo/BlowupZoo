/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Profile.CandidateInputs
public import NavierStokes.Nonuniqueness.Exact.Profile.Restriction
public import NavierStokes.Nonuniqueness.Exact.Profile.SettingLink
public import NavierStokes.Nonuniqueness.Exact.Profile.FieldsRefined
public import NavierStokes.Nonuniqueness.Exact.Constants.Profile
public import NavierStokes.Nonuniqueness.Exact.Candidates.SobolevFields
public import Upstream.PDEAtlas.Fluid.NavierStokes.Selfsimilar.MassFieldGram
import PDE.Fluid.NavierStokes.Nonuniqueness.ClassicalProfile
import FloatLib.Tactic.Interval

/-!
# Proposition 1 for the November profile, from the printed bounds of Section 4.5.1

## Motivation

`Profile.exists_profilePerturbation` proves Proposition 1 of arXiv:2509.25116v3 (p. 6) for all data
that satisfy a list of hypotheses. For the profile of November 2026, which printed bounds of
Section 4.5.1 are enough, and is anything else left to assume?

## The idea

Nothing else. The data of Section 4.3 are built from the November fields: the 18 fields
`q_j = λ̄_j⁻¹ Q ψ̄_j 1_Ω` in `L²(ℝ³)³`, the 18 inverse fields `φ_j^U` in `H¹(ℝ³)³`, the right
sides `f_j = 𝓛^U φ_j^U`, and the profile as `W^{1,∞}` coefficients on every ball
(`profileFields`). The stored pressure of `φ_j^U` does not enter: a gradient pairs to zero with
a divergence-free test field, so (4.13) holds with `f_j` as it is.

Each hypothesis of the proposition is then one of the printed statements about functions:

* (4.23) on every ball `B(0, ρ)`, `ρ ≥ 32`, follows from Lemma 3 for the setting of the even
  sector, with (4.70), (4.71), (4.72), (4.74), (4.76) and (4.77); the tail constant of (4.73) is
  proved. The residual bound (4.77) is used at the zero extension of the field.
* (4.84) bounds the Gram matrix of the `q_j`, (4.86) the weak gradients of the `φ_j^U`, (4.85)
  their interaction, (4.79) the map `G^U`, and (4.65) the load.

The arithmetic of Section 4.5.2 gives Assumption 6 for the printed constants.

## Main results

All of them are about one example, the November data.

* `November.weakProfileResidual`: the first equation of Assumption 1 for the November profile,
  in the weak form that Proposition 1 uses.
* `November.exists_profilePerturbation_of_bounds` (all data of Section 4.3 over the November
  profile, all inputs within the printed bounds): Proposition 1 from (4.65) and the bounds on the
  balls.
* `November.profileFields`: the data of Section 4.3 for the November fields.
* `November.le_profileForm_even`: the linear estimate (4.23) on every ball `B(0, ρ)`, `ρ ≥ 32`, with
  `M₁`, `M₂` of (4.20) at the printed bounds, from the statements (4.70) to (4.72), (4.74),
  (4.76) and (4.77).
* `November.exists_correction`: the correction `U₁` with the refined bounds (4.43), the form of
  Proposition 1 that Section 4.4 uses, from the statements of `exists_profilePerturbation_of_inputs`
  and (4.80).
* `November.exists_profilePerturbation_of_inputs`: Proposition 1 with
  `C = 2 (1 + 4.29) / a^U`, `a^U = 0.0541`, from the statements (4.65), (4.70) to (4.72),
  (4.74), (4.76), (4.77), (4.79) and (4.84) to (4.86). No other hypothesis.

## Relations

`Profile.Fields`, `Profile.Fields.exists_profilePerturbation` (`Exact/Profile/Restriction.lean`)
build the ball problems from whole-space fields; `Profile.BallProblems.le_profileForm_of_sector`
(`Exact/Profile/SettingLink.lean`) is the estimate (4.23) from a setting of the even sector;
`profileBoundedMapping` is in `Constants/Profile.lean`. The fields are those of
`Candidates/SobolevFields.lean` and `Candidates/FiniteRank.lean`, the setting is
`November.evenSetting` (`Ball/NovemberSetting.lean`). The Gram bound is
`Selfsimilar.dotProduct_gram_massField_le`, the background is
`SobolevSpace.lipschitzCoefficient`. The correction with (4.43) is
`Profile.Fields.exists_correction_refined` (`Exact/Profile/FieldsRefined.lean`). The estimate
for the eigenpair problem is `November.le_finiteRankForm_odd`
(`Candidates/EigenpairPerturbation.lean`). `Candidates/Certified.lean` removes the hypotheses (4.65)
and (4.85) with their certificates.

## What stays open

The statements (4.65), (4.70) to (4.72), (4.74), (4.76), (4.77), (4.79) and (4.84) to (4.86)
for the November data are hypotheses here. All eleven are theorems:
`November.exists_profilePerturbation` (`Candidates/CertifiedBounds.lean`) has no hypothesis. (4.80)
is not a hypothesis of Proposition 1 as printed: the bound of `‖U‖_{L²}` does not use it. It is one
of `exists_correction`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set SobolevSpace SobolevSpace.GraphSpace NavierStokes.Symmetry
open NavierStokes.SpectralProfile PDE PDE.Fluid.Stokes.Ball
open scoped ENNReal RealInnerProductSpace Sobolev SobolevSpace.WholeSpaceHilbert Matrix

namespace NavierStokes.Nonuniqueness.Exact

local notation "H" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))
local notation "Vb" ρ => IncompressibleFlow.SolenoidalSpace
  (ZeroBoundaryVectorSpace.divergence (n := 3) (Ω := Metric.ball (0 : ℝ^3) ρ))

namespace November

/-- **The November profile satisfies its equation weakly, with the residual `E^U`**: the first
equation of Assumption 1 (pp. 5-6) tested with divergence-free fields. -/
theorem weakProfileResidual : WeakProfileResidual Ubar profile.stationaryResidual :=
  profile.weakProfileResidual profile_scale_pos

/-- **Proposition 1 (p. 6) for the November profile, from the bounds of Section 4.5.1 on the
balls.** Let `P` be data of Section 4.3 over the November profile `Ū` and its residual `E^U`,
and let `s` be inputs within the printed bounds (4.72) to (4.74), (4.76), (4.77), (4.79),
(4.80), (4.84) to (4.86), with `0 ≤ G` and `0 ≤ I` (`hG`, `hI`). Assume (4.65) (`h65`), and on
every ball `B(0, ρ)`, `ρ ≥ ρ₀`: the coercivity (4.23) with the constants `M₁`, `M₂` of `s` and
`η₁ = 0.1909` (`h423`); the Gram bound (4.84) (`h484`); the gradient bound (4.86) (`h486`); the
interaction bound (4.85) (`h485`). Assume the bound (4.79) of `G^U` in `L²(ℝ³)` (`h479`).
Then there is a divergence-free `U ∈ H¹(ℝ³)³` that satisfies (1.16), with

`‖U‖_{L²} ≤ 2 (1 + Θ_φ) / a^U · ε_U`,  `a^U = 0.0541`, `ε_U = 4.97·10⁻⁶`.

The proof is `Profile.exists_profilePerturbation`. Proved here, and so no longer hypotheses: `Ū` is
even and axisymmetric, measurable, with a locally integrable square; it satisfies its equation
weakly (`weakProfileResidual`); Assumption 6 holds (`profileBoundedMapping`); and (4.65) bounds the
load on every ball (`Profile.BallProblems.abs_load_le`). -/
theorem exists_profilePerturbation_of_bounds {F : Type*} [Fintype F] {ρ₀ : ℝ}
    (P : Profile.BallProblems F Ubar profile.stationaryResidual ρ₀)
    {s : ProfileInputs} (hs : s.Certified) (hG : 0 ≤ s.G) (hI : 0 ≤ s.I) (h65 : ProfileResidualLe)
    (h423 : ∀ ρ, ρ₀ ≤ ρ → ∀ u ∈ evenSector ρ,
      (1 / 4 - eta1 - s.M2) *
          ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 +
        (1 - s.M1) *
          ‖ZeroBoundaryVectorSpace.gradient (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 ≤
            P.profileForm ρ u u)
    (h484 : ∀ ρ, ρ₀ ≤ ρ → ∀ c : F → ℝ,
      c ⬝ᵥ (Matrix.gram ℝ (P.qB ρ)) *ᵥ c ≤ s.ΘQ * ∑ j, c j ^ 2)
    (h486 : ∀ ρ, ρ₀ ≤ ρ →
      ∑ j, ‖ContinuousLinearMap.l2MatrixTransport (P.gradTop ρ j)‖ ^ 2 ≤ s.G ^ 2)
    (h485 : ∀ ρ, ρ₀ ≤ ρ → ∑ i, ∑ j,
      ‖ContinuousLinearMap.l2MatrixTransport (P.gradTop ρ j) (P.φB ρ i)‖ ^ 2 ≤ s.I ^ 2)
    (h479 : ∀ w : H, ‖Stationary.massCLM (P.G w)‖ ≤ s.Θφ * ‖Stationary.massCLM w‖) :
    ∃ U : H, ProfilePerturbation Ubar profile.stationaryResidual epsU (2 * (1 + s.Θφ) / aU) U := by
  have hc : Continuous Ubar := profile.locallyLipschitz_cartesianVelocity.continuous
  exact Profile.exists_profilePerturbation P profile.isEvenAxisymmetric_cartesianVelocity
    hc.aestronglyMeasurable ((continuous_norm.comp hc).pow 2).locallyIntegrable
    weakProfileResidual (profileBoundedMapping hs) (by rw [epsU]; interval) hs.ΘQ_nonneg hG hI h423
    (fun ρ hρ v _ ↦ P.abs_load_le memLp_stationaryResidual (by rw [epsU]; interval) h65 hρ v)
    h484 h486 h485 hs.Θφ_nonneg h479

/-! ### The data of Section 4.3 for the November fields -/

/-- **(4.13) for the even November fields, without the pressure**: for every smooth compactly
supported divergence-free `φ`, `⟨φ_j^U, (𝓛^U)* φ⟩ = ⟨𝓛^U φ_j^U, φ⟩`. The stored pressure of
`integral_inner_profileAdjoint_phiEvenH1` pairs to zero with `φ`. So `f_j := 𝓛^U φ_j^U` is a
right side `Q ψ̄_j + r_j` of (4.13), with `r_j` the field `residualEven j`. -/
theorem integral_inner_profileAdjoint_phiEvenH1_eq (j : Fin 18) {φ : ℝ^3 → ℝ^3}
    (hφ : IsSolenoidalTestField φ) :
    ∫ x, ⟪Stationary.representative (phiEvenH1 j) x, profileAdjoint Ubar φ x⟫ =
      ∫ x, ⟪stationaryVelocityLinearization Ubar (phiEven j) x, φ x⟫ := by
  have hs := rawInverseEven_scale_pos j
  have hL := (decayingFieldBounds_phiEven j).memLp_two_stationaryVelocityLinearization
    (profile.baseFieldBounds profile_scale_pos)
  have hφ2 : MemLp φ 2 volume := hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1
  have hP : MemLp (gradient (rawInverseEven j).cartesianPressure) 2 volume := by
    refine memLp_piLp_iff.mpr fun i ↦ ?_
    simpa only [gradient_apply_eq_partialDeriv] using
      (rawInverseEven j).memLp_two_partialDeriv_cartesianPressure hs i
  have hzero := integral_inner_gradient_eq_zero
    (((rawInverseEven j).memLp_two_cartesianPressure hs).locallyIntegrable (by norm_num))
    ((rawInverseEven j).hasWeakDerivativeOn_cartesianPressure hs)
    (fun i ↦ ((rawInverseEven j).memLp_two_partialDeriv_cartesianPressure hs i).locallyIntegrable
      (by norm_num)) hφ
  rw [integral_inner_profileAdjoint_phiEvenH1 j hφ]
  unfold pressureEven
  simp only [inner_sub_left]
  rw [integral_sub (integrable_inner_of_memLp_two hL hφ2) (integrable_inner_of_memLp_two hP hφ2),
    hzero, sub_zero]

/-- **The data of Section 4.3 for the November fields**: the 18 fields `q_j^U` in `L²(ℝ³)³`, the
18 inverse fields `φ_j^U` in `H¹(ℝ³)³`, the right sides `f_j = 𝓛^U φ_j^U` of (4.13), the profile
`Ū` as `W^{1,∞}` coefficients on every ball, and the residual `E^U`. The radius `ρ₀` is `32`,
the radius of `Ω`. -/
def profileFields : Profile.Fields (Fin 18) Ubar profile.stationaryResidual 32 where
  q := qEvenL2
  Φ := phiEvenH1
  f := fun j ↦ stationaryVelocityLinearization Ubar (phiEven j)
  f_memLp := fun j ↦ (decayingFieldBounds_phiEven j).memLp_two_stationaryVelocityLinearization
    (profile.baseFieldBounds profile_scale_pos)
  divergenceFree := divergenceCLM_phiEvenH1
  even := phiEvenH1_mem_evenSectorH1
  inverseField_eq := fun j _ hφ _ ↦ integral_inner_profileAdjoint_phiEvenH1_eq j hφ
  gradient_bound := fun j ↦
    (decayingFieldBounds_phiEven j).exists_gradientRepresentative_bound (divergence_phiEven j)
  background := fun _ ↦ SobolevSpace.lipschitzCoefficient
    profile.locallyLipschitz_cartesianVelocity Metric.isOpen_ball Metric.isBounded_ball
  background_ae := fun _ _ i ↦ SobolevSpace.lipschitzCoefficient_base_ae _ _ _ i
  background_div := fun _ _ ↦ SobolevSpace.sum_lipschitzCoefficient_deriv _ _ _
    ((volume.ae_ne (0 : ℝ^3)).mono fun _ hx ↦ profile.divergence_cartesianVelocity hx)
  residual_memLp := fun _ ↦ memLp_stationaryResidual.restrict _

/-! ### The printed bounds in the form that Proposition 1 uses -/

/-- **(4.84) as a bound of the Gram matrix**: the statement `EvenCoefficientsLe` about functions
gives `cᵀ G c ≤ 5.25 |c|²` for the Gram matrix `G` of the fields `q_j^U` in `L²(ℝ³)³`. -/
theorem dotProduct_gram_qEvenL2_le (h84 : EvenCoefficientsLe) (c : Fin 18 → ℝ) :
    c ⬝ᵥ (Matrix.gram ℝ qEvenL2) *ᵥ c ≤ 525 / 100 * ∑ j, c j ^ 2 :=
  Selfsimilar.dotProduct_gram_massField_le qEven memLp_two_qEven (by interval) h84 c

/-- **(4.86) as a bound of the weak gradients**: bounds `ρ_j` of the Frobenius norms of the
classical derivatives `∇φ_j^U` away from the origin bound the Frobenius norms of the weak
gradients almost everywhere. -/
theorem sqrt_sum_sq_gradientRepresentative_phiEvenH1_le {ρ : Fin 18 → ℝ}
    (h : ∀ j, ∀ x : ℝ^3, x ≠ 0 →
      √(∑ i : Fin 3, ‖fderiv ℝ (phiEven j) x (EuclideanSpace.single i 1)‖ ^ 2) ≤ ρ j)
    (j : Fin 18) : ∀ᵐ x ∂(volume : Measure (ℝ^3)),
      √(∑ k, ∑ i, Stationary.gradientRepresentative (phiEvenH1 j) x k i ^ 2) ≤ ρ j :=
  (decayingFieldBounds_phiEven j).sqrt_sum_sq_gradientRepresentative_le (divergence_phiEven j)
    (h j)

/-- **The interaction aggregate of (4.85) in the weak gradients**: the sum of the integrals of
`|φ_i^U · ∇φ_j^U|²`, written with the representatives of the fields in `H¹(ℝ³)³`, is the sum
written with the classical derivatives. -/
theorem sum_integral_interaction_phiEvenH1 :
    ∑ i, ∑ j, ∫ x, ∑ k, (∑ l, Stationary.gradientRepresentative (phiEvenH1 j) x k l *
        Stationary.representative (phiEvenH1 i) x l) ^ 2 =
      ∑ i, ∑ j, ∫ x, ‖fderiv ℝ (phiEven j) x (phiEven i x)‖ ^ 2 := by
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ integral_congr_ae ?_
  filter_upwards [gradientRepresentative_phiEvenH1_ae j, representative_phiEvenH1_ae i]
    with x hx hφ
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [continuousLinearMap_apply_coordinate]
  congr 1
  exact Finset.sum_congr rfl fun l _ ↦ by rw [hx k l, hφ]

/-- **The linear estimate (4.23) for the November data**, p. 34, on every ball `B(0, ρ)`,
`ρ ≥ 32`, with the constants `M₁ = K₅ + K₆ / (1 - ε₄)²` and
`M₂ = η₂ M₁ + ε₃ ‖λ_max(Q)‖_∞ + Θ_r` of (4.20) at the printed bounds of Section 4.5.1:

`(¼ - η₁ - M₂) ‖u‖² + (1 - M₁) ‖∇u‖² ≤ ⟨L^U u, u⟩ - ⟨L_ap^U u, u⟩`

for every even divergence-free `u ∈ H¹₀(B(0, ρ))³`. It follows from the statements (4.70),
(4.71), (4.72), (4.74), (4.76) and (4.77); the tail bound (4.73) is proved. The proof is
`Profile.BallProblems.le_profileForm_of_sector` for the even setting of the November data, and the
monotonicity of `M₁`, `M₂` in `ε₃`, `ε₄`. -/
theorem le_profileForm_even (h70 : CompensationNonneg) (h71 : StrainCompensation)
    (h72 : CompensationLe) (h74 : EvenCaptureLe h70 h72) (h76 : GramErrorsLe h70 h72)
    (h77 : EvenResidualLe) {ρ : ℝ} (hρ : 32 ≤ ρ) (u : Vb ρ) (hu : u ∈ evenSector ρ) :
    (1 / 4 - eta1 - ProfileInputs.printed.M2) *
        ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 +
      (1 - ProfileInputs.printed.M1) *
        ‖ZeroBoundaryVectorSpace.gradient (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 ≤
      profileFields.ballProblems.profileForm ρ u u := by
  -- The even setting, with its constants from (4.74) and (4.76).
  have hnn : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^3) 32)), ∀ v : ℝ^3,
      0 ≤ ⟪QBall x v, v⟫ := QBall_ae.mono fun x hx v ↦ by rw [hx]; exact h70 x v
  have hle : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^3) 32)), ∀ v : ℝ^3,
      ⟪QBall x v, v⟫ ≤ 447 / 100 * ‖v‖ ^ 2 := QBall_ae.mono fun x hx v ↦ by rw [hx]; exact h72 x v
  have hΛ : (0 : ℝ) ≤ 447 / 100 := by interval
  have hη : 0 < eta2 := by rw [eta2]; interval
  have h76' := h76.1
  have h74' : (evenSetting h70 h72).IsK6 (449 / 1000) := h74
  have hK₅ := evenSetting_isApproximationRate h70 h72
  unfold evenSetting at h76' h74' hK₅
  obtain ⟨hε₃, hG, hε₄⟩ := h76'
  -- (4.77) in the form of the link: with the inner products in the order of the setting.
  have hΘ : ∀ w : ℝ^3 → ℝ^3, MemLp w 2 volume →
      IncompressibleFlow.DistributionallyDivergenceFree w → IsEvenAxisymmetric w →
      |∑ j, (∫ x, ⟪(evenEigenTable.eigenvalue j)⁻¹ • Q x (psiEven j x), w x⟫) *
          ((∫ x, ⟪stationaryVelocityLinearization Ubar (phiEven j) x, w x⟫) -
            ∫ x, ⟪Q x (psiEven j x), w x⟫)| ≤
        454 / 10 ^ 6 * ∫ x, ‖w x‖ ^ 2 := by
    intro w hw hdiv hev
    have h := h77 w hw hdiv hev
    unfold coordEven residualEven qEven at h
    have hL (j : Fin 18) :=
      (decayingFieldBounds_phiEven j).memLp_two_stationaryVelocityLinearization
        (profile.baseFieldBounds profile_scale_pos)
    refine le_of_eq_of_le (congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)) h
    congr 1
    · exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ real_inner_comm _ _)
    · rw [← integral_sub (integrable_inner_of_memLp_two (hL j) hw)
        (integrable_inner_of_memLp_two (memLp_two_Q_psiEven j) hw)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (inner_sub_left _ _ _).symm)
  -- The retained modes are represented by the functions `psiEven`.
  have hψ : ∀ j, (sectorValue 32 false (evenEigenTable.mode j) : ℝ^3 → ℝ^3)
      =ᵐ[volume.restrict (Metric.ball (0 : ℝ^3) 32)] psiEven j := by
    intro j
    unfold psiEven
    generalize evenEigenTable.mode j = v
    exact Filter.EventuallyEq.rfl
  have hq : ∀ j i, (qEvenL2 j i : ℝ^3 → ℝ) =ᵐ[volume] fun x ↦
      ((evenEigenTable.eigenvalue j)⁻¹ • Q x (psiEven j x)) i :=
    fun j i ↦ Selfsimilar.massField_apply_ae (qEven j) (memLp_two_qEven j) i
  have hlink := Profile.BallProblems.le_profileForm_of_sector profileFields.ballProblems le_rfl
    evenEigenTable QBall QBall_symm hnn hΛ hle hη (memLp_Q ∞) QBall_ae
    (fun x hx ↦ Q_eq_zero_of_le hx) hG (hε₄.trans_lt (by interval)) hK₅ h74' (by interval)
    (by interval) (fun _ _ i j ↦ SobolevSpace.lipschitzCoefficient_deriv_ae
      profile.locallyLipschitz_cartesianVelocity Metric.isOpen_ball Metric.isBounded_ball i j)
    (fun x hx ↦ ⟨profile.differentiableAt_cartesianVelocity hx, fun w ↦ by
      rw [neg_mul]
      exact h71 x hx w⟩) psiEven hψ hq hΘ hρ u hu
  -- The weight and the bound of `Q` in the setting are `η₂` and `4.47`.
  have hη₂ : (evenEigenTable.setting QBall QBall_symm hnn hΛ hle hη).η₂ = eta2 := rfl
  have hlamQ : (evenEigenTable.setting QBall QBall_symm hnn hΛ hle hη).lamQ = 447 / 100 := rfl
  generalize evenEigenTable.setting QBall QBall_symm hnn hΛ hle hη = S
    at hε₃ hε₄ hlink hη₂ hlamQ
  -- The printed constants dominate those of the setting.
  have hM1 : M1 (447 / 100 * (1024 / 10000)) (449 / 1000) S.ε₄ ≤ ProfileInputs.printed.M1 :=
    M1_le_M1 le_rfl le_rfl (by rw [ProfileInputs.printed]; interval) hε₄
      (by rw [ProfileInputs.printed]; interval)
  have hM2 : M2 S.η₂ (M1 (447 / 100 * (1024 / 10000)) (449 / 1000) S.ε₄) S.ε₃ S.lamQ
      (454 / 10 ^ 6) ≤ ProfileInputs.printed.M2 := by
    rw [hη₂, hlamQ]
    exact M2_le_M2 (by rw [eta2]; interval) hM1 hε₃ (by rw [ProfileInputs.printed]; interval)
      (by interval) le_rfl le_rfl
  refine le_trans ?_ hlink
  gcongr

/-- **Proposition 1 (Exact self-similar profile), p. 6, for the November profile, from the
printed bounds of Section 4.5.1.** Assume the statements (4.65), (4.70), (4.71), (4.72),
(4.74), (4.76), (4.77), (4.79), (4.84), (4.85) and (4.86) for the November data. Then there
is a divergence-free `U ∈ H¹(ℝ³)³` that satisfies (1.16) for the November profile `Ū` and its
residual `E^U`, with

`‖U‖_{L²} ≤ 2 (1 + 4.29) / a^U · ε_U`,  `a^U = 0.0541`, `ε_U = 4.97·10⁻⁶`.

This is the paper's route: the data of Section 4.3 are `profileFields`, the fixed point is
`Profile.Fields.exists_profilePerturbation`, (4.23) is `le_profileForm_even`, and Assumption 6 is
the arithmetic of Section 4.5.2 at the printed bounds (`profileBoundedMapping`). Nothing else is
assumed. -/
theorem exists_profilePerturbation_of_inputs (h65 : ProfileResidualLe) (h70 : CompensationNonneg)
    (h71 : StrainCompensation) (h72 : CompensationLe) (h74 : EvenCaptureLe h70 h72)
    (h76 : GramErrorsLe h70 h72) (h77 : EvenResidualLe) (h79 : EvenAmplificationLe)
    (h84 : EvenCoefficientsLe) (h85 : InteractionAggregateLe) (h86 : GradAggregateLe) :
    ∃ U : H, ProfilePerturbation Ubar profile.stationaryResidual epsU
      (2 * (1 + 429 / 100) / aU) U := by
  obtain ⟨ρ, hρ, hρsum⟩ := h86
  have hc : Continuous Ubar := profile.locallyLipschitz_cartesianVelocity.continuous
  have hs := ProfileInputs.printed_certified
  exact profileFields.exists_profilePerturbation profile.isEvenAxisymmetric_cartesianVelocity
    hc.aestronglyMeasurable ((continuous_norm.comp hc).pow 2).locallyIntegrable
    weakProfileResidual (profileBoundedMapping hs) (by rw [epsU]; interval) hs.ΘQ_nonneg
    (by rw [ProfileInputs.printed]; interval) (by rw [ProfileInputs.printed]; interval)
    (fun _ hρ' u hu ↦ le_profileForm_even h70 h71 h72 h74 h76 h77 hρ' u hu) memLp_stationaryResidual
    (ENNReal.toReal_le_of_le_ofReal (by rw [epsU]; interval) h65)
    (fun c ↦ dotProduct_gram_qEvenL2_le h84 c)
    (fun j ↦ sqrt_sum_sq_gradientRepresentative_phiEvenH1_le hρ j)
    (Real.sqrt_le_iff.mp hρsum).2
    (sum_integral_interaction_phiEvenH1.le.trans (Real.sqrt_le_iff.mp h85).2)
    (by interval) (fun w ↦ norm_massCLM_GEvenH1_le h79 w)

/-- **The correction of the November profile with the refined bounds (4.43)**, p. 37, from the
printed bounds of Section 4.5.1. Assume the statements (4.65), (4.70), (4.71), (4.72), (4.74),
(4.76), (4.77), (4.79), (4.80), (4.84), (4.85) and (4.86). Then there is a divergence-free `U₁`
in the even class of `H¹(ℝ³)³` with

`(a^U / b^U) ‖U₁‖₂² + ‖∇U₁‖₂² ≤ R_U²`,  `p ‖U₁‖₂ + q ‖∇U₁‖₂ ≤ J(a^U, b^U, c^U, ε_U; p, q)`
for all `p, q ≥ 0`,

such that `U = U₁ + G^U U₁` satisfies (1.16). This is the form of Proposition 1 that Section 4.4
uses: (4.95), (4.96), (4.97) and (4.100) evaluate `J` at the weights they need. The constant
`c^U = 0.00037` is above the right side of (4.41) by (4.94), and `4 a^U b^U > (c^U)²`. -/
theorem exists_correction (h65 : ProfileResidualLe) (h70 : CompensationNonneg)
    (h71 : StrainCompensation) (h72 : CompensationLe) (h74 : EvenCaptureLe h70 h72)
    (h76 : GramErrorsLe h70 h72) (h77 : EvenResidualLe) (h79 : EvenAmplificationLe)
    (h80 : EvenGradAmplificationLe) (h84 : EvenCoefficientsLe) (h85 : InteractionAggregateLe)
    (h86 : GradAggregateLe) :
    ∃ U₁ ∈ evenSectorH1,
      aU / bU * ‖Stationary.massCLM U₁‖ ^ 2 + ‖Stationary.gradientCLM U₁‖ ^ 2 ≤
        ProfileInputs.printed.R ^ 2 ∧
      (∀ p q : ℝ, 0 ≤ p → 0 ≤ q →
        p * ‖Stationary.massCLM U₁‖ + q * ‖Stationary.gradientCLM U₁‖ ≤ JU p q) ∧
      Stationary.divergenceCLM U₁ = 0 ∧
      ProfilePerturbationEquation Ubar profile.stationaryResidual
        (Stationary.representative (U₁ + GEvenH1 U₁)) := by
  obtain ⟨ρ, hρ, hρsum⟩ := h86
  have hc : Continuous Ubar := profile.locallyLipschitz_cartesianVelocity.continuous
  have hs := ProfileInputs.printed_certified
  exact profileFields.exists_correction_refined profile.isEvenAxisymmetric_cartesianVelocity
    hc.aestronglyMeasurable ((continuous_norm.comp hc).pow 2).locallyIntegrable
    weakProfileResidual (profileBoundedMapping hs) (by rw [epsU]; interval) hs.ΘQ_nonneg
    (by rw [ProfileInputs.printed]; interval) (by rw [ProfileInputs.printed]; interval)
    (by linarith [discriminant_gt])
    (fun _ hρ' u hu ↦ le_profileForm_even h70 h71 h72 h74 h76 h77 hρ' u hu) memLp_stationaryResidual
    (ENNReal.toReal_le_of_le_ofReal (by rw [epsU]; interval) h65)
    (fun c ↦ dotProduct_gram_qEvenL2_le h84 c)
    (fun j ↦ sqrt_sum_sq_gradientRepresentative_phiEvenH1_le hρ j)
    (Real.sqrt_le_iff.mp hρsum).2
    (sum_integral_interaction_phiEvenH1.le.trans (Real.sqrt_le_iff.mp h85).2)
    hs.Θφ_nonneg hs.Θdφ_nonneg (fun w ↦ norm_massCLM_GEvenH1_le h79 w)
    (fun w ↦ norm_gradientCLM_GEvenH1_le h80 w)
    (cLower_lt_cU hs SobolevSpace.Inequalities.sobolevProductConstantThree_pos.le le_rfl).le

end November

end NavierStokes.Nonuniqueness.Exact
