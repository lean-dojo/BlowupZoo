/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.NavierStokes.Nonuniqueness.BallCorrection
public import NavierStokes.Nonuniqueness.Profile.FrozenCandidate
public import NavierStokes.Nonuniqueness.Profile.ReferenceField
public import NavierStokes.Nonuniqueness.Correction.BallCorrection
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.WeakEquation
import NavierStokes.Nonuniqueness.Profile.WeakResidual
import PDE.Fluid.NavierStokes.Nonuniqueness.ProfileWeakLimit
import NavierStokes.Nonuniqueness.Profile.CandidateSymmetry

/-!
# The exact self-similar profile

Proposition 1 of Hou, Wang and Yang (arXiv:2509.25116v3) gives an exact profile
`Ũ = Ū + U₁ + U₂` near the frozen candidate `Ū`: `U₁ ∈ H¹(ℝ³)` is the weak limit of bounded-domain
corrections on the balls `B(0,ρ)` (their (4.39)), `U₂ = G U₁ = ∑ⱼ ⟪qⱼ, U₁⟫ φⱼ` its finite-rank
reconstruction (4.26), and `Ũ` solves the weak profile equation against every smooth compactly
supported divergence-free field.

`IsExactCorrectionSplit w₁ w₂` collects what is used downstream: both parts even and solenoidal,
the radii `r₀`, `r₁` of `w₁`, the bounds of `w₂` from the finite-rank map norms (`L²`, pointwise,
pointwise gradient), and the weak profile equation of `Ū + w₁ + w₂`. `exactCorrectionCore` and
`exactCorrectionFiniteRank` are a split with these properties whenever one exists, and
`exactProfile = Ū + exactCorrectionCore + exactCorrectionFiniteRank`. The existence of a split is
`exists_isExactCorrectionSplit_of_ball`: from bounded-domain corrections for every `ρ ≥ 32` in
the form of `exists_solenoidal_transport_correction_of_finiteRank_on`, with ball data restricted
from whole-space finite-rank fields, the general limit theorem
`Nonuniqueness.exists_weakProfileEquation_of_ball_corrections` applies with the weak residual of
the candidate (`CandidateCoefficients.integral_weakProfileDensity_cartesianVelocity`); the weak
linearized equation of decaying finite-rank fields is
`FiniteRank.DecayingCoefficients.integral_inner_profileAdjoint`. For the frozen candidate
and its bounded-domain correction, `exists_isExactCorrectionSplit_of_ball_corrections` supplies all
ball data from the forms of `exists_ball_correction_of_certificates`, leaving the even
finite-rank fields, the bounded-domain corrections and the map-norm bounds of `U₂`, and
`exists_isExactCorrectionSplit_of_certificates` takes the corrections from the profile
certificates. Given a split, `exactProfile_spec_of_exists` and `exactProfile_sub_bounds_of_exists`
state Proposition 1.

The near field `Ũ - (1 - χ) |ξ|⁻¹ A` is square integrable for every choice of the correction
(`exactProfile_nearField_memLp`), and the profile is the smooth reference field plus a
whole-space `H¹` velocity (`exists_exactProfile_ae_eq_referenceField_add`).

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3).
  Proposition 1 and its proof in Section 4.3: the split (4.26) and the weak limit of (4.39).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace NavierStokes.Nonuniqueness
open SpectralProfile
open scoped ENNReal RealInnerProductSpace Sobolev SobolevSpace.WholeSpaceHilbert

set_option linter.missingDocs true

local notation "H" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))
local notation "M" => PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 univ)
local notation "Vb" ρ => IncompressibleFlow.SolenoidalSpace
  (ZeroBoundaryVectorSpace.divergence (n := 3) (Ω := Metric.ball (0 : ℝ^3) ρ))

/-- The pointwise Frobenius norm of the weak gradient of a whole-space `H¹` velocity. -/
def gradientNorm (w : H) (x : ℝ^3) : ℝ :=
  √(∑ i, ∑ j, Stationary.gradientRepresentative w x i j ^ 2)

/-- The properties of a split `w₁ + w₂` of the exact correction of the frozen candidate: `w₁`
is the `H¹` part with the radii `r₀`, `r₁`, `w₂` the finite-rank part with the bounds given by
the map norms `G^U`, `G^U_∞`, `G^U_∇` at `‖w₁‖ ≤ r₀`, both even and solenoidal, and the candidate
plus `w₁ + w₂` is a weak profile. -/
structure IsExactCorrectionSplit (w₁ w₂ : H) : Prop where
  /-- The `H¹` part is solenoidal. -/
  divergence_fst : Stationary.divergenceCLM w₁ = 0
  /-- The finite-rank part is solenoidal. -/
  divergence_snd : Stationary.divergenceCLM w₂ = 0
  /-- The `H¹` part is even axisymmetric. -/
  mem_evenSectorH1_fst : w₁ ∈ evenSectorH1
  /-- The finite-rank part is even axisymmetric. -/
  mem_evenSectorH1_snd : w₂ ∈ evenSectorH1
  /-- The `L²` radius of the `H¹` part. -/
  norm_massCLM_fst_le : ‖Stationary.massCLM w₁‖ ≤ (Frozen.r0 : ℝ)
  /-- The gradient radius of the `H¹` part. -/
  norm_gradientCLM_fst_le : ‖Stationary.gradientCLM w₁‖ ≤ (Frozen.r1 : ℝ)
  /-- The `L²` bound of the finite-rank part. -/
  norm_massCLM_snd_le : ‖Stationary.massCLM w₂‖ ≤ (Frozen.mapNorm : ℝ) * Frozen.r0
  /-- The pointwise bound of the finite-rank part. -/
  norm_representative_snd_le : ∀ᵐ x ∂volume,
    ‖Stationary.representative w₂ x‖ ≤ (Frozen.pointwiseMapNorm : ℝ) * Frozen.r0
  /-- The pointwise gradient bound of the finite-rank part. -/
  gradientNorm_snd_le : ∀ᵐ x ∂volume,
    gradientNorm w₂ x ≤ (Frozen.gradientMapNorm : ℝ) * Frozen.r0
  /-- The candidate plus the correction is a weak profile. -/
  weakProfileEquation :
    WeakProfileEquation (frozenCandidate.cartesianVelocity + Stationary.representative (w₁ + w₂))

/-- A split of the exact correction of the frozen candidate, chosen among the splits with the
properties `IsExactCorrectionSplit` when one exists. -/
def exactCorrectionSplit : H × H :=
  Classical.epsilon fun p : H × H ↦ IsExactCorrectionSplit p.1 p.2

/-- The `H¹` part `U₁` of the exact correction. -/
def exactCorrectionCore : H := exactCorrectionSplit.1

/-- The finite-rank part `U₂` of the exact correction. -/
def exactCorrectionFiniteRank : H := exactCorrectionSplit.2

/-- The exact correction `U₁ + U₂` of the frozen candidate. -/
def exactCorrection : H := exactCorrectionCore + exactCorrectionFiniteRank

/-- The exact profile `Ũ = Ū + U₁ + U₂`. -/
def exactProfile : ℝ^3 → ℝ^3 :=
  frozenCandidate.cartesianVelocity + Stationary.representative exactCorrection

/-- If some split of the exact correction exists, the chosen one has the properties. -/
theorem isExactCorrectionSplit_of_exists (h : ∃ w₁ w₂, IsExactCorrectionSplit w₁ w₂) :
    IsExactCorrectionSplit exactCorrectionCore exactCorrectionFiniteRank := by
  obtain ⟨w₁, w₂, hw⟩ := h
  exact Classical.epsilon_spec (p := fun p : H × H ↦ IsExactCorrectionSplit p.1 p.2)
    ⟨(w₁, w₂), hw⟩

/-- **Proposition 1 (exact profile).** Given a split of the exact correction: the correction is
solenoidal, its `H¹` part has the radii `r₀`, `r₁`, and the exact profile is an even
axisymmetric weak profile. -/
theorem exactProfile_spec_of_exists (h : ∃ w₁ w₂, IsExactCorrectionSplit w₁ w₂) :
    Stationary.divergenceCLM exactCorrection = 0 ∧
      ‖Stationary.massCLM exactCorrectionCore‖ ≤ (Frozen.r0 : ℝ) ∧
      ‖Stationary.gradientCLM exactCorrectionCore‖ ≤ (Frozen.r1 : ℝ) ∧
      WeakProfileEquation exactProfile ∧ IsEvenAxisymmetric exactProfile := by
  have hs := isExactCorrectionSplit_of_exists h
  refine ⟨?_, hs.norm_massCLM_fst_le, hs.norm_gradientCLM_fst_le, hs.weakProfileEquation, ?_⟩
  · rw [exactCorrection, map_add, hs.divergence_fst, hs.divergence_snd, add_zero]
  · exact frozenCandidate.isEvenAxisymmetric_cartesianVelocity.add
      (mem_evenSectorH1_iff.mp (add_mem hs.mem_evenSectorH1_fst hs.mem_evenSectorH1_snd))

/-- **Bounds of the finite-rank part `U₂`.** Given a split of the exact correction:
`‖U₂‖_{L²} ≤ G^U r₀`, `‖U₂‖_∞ ≤ G^U_∞ r₀` and `‖∇U₂‖_∞ ≤ G^U_∇ r₀`, the gradient in the
pointwise Frobenius norm. -/
theorem exactProfile_sub_bounds_of_exists (h : ∃ w₁ w₂, IsExactCorrectionSplit w₁ w₂) :
    ‖Stationary.massCLM exactCorrectionFiniteRank‖ ≤ (Frozen.mapNorm : ℝ) * Frozen.r0 ∧
      (∀ᵐ x ∂volume, ‖Stationary.representative exactCorrectionFiniteRank x‖ ≤
        (Frozen.pointwiseMapNorm : ℝ) * Frozen.r0) ∧
      ∀ᵐ x ∂volume, gradientNorm exactCorrectionFiniteRank x ≤
        (Frozen.gradientMapNorm : ℝ) * Frozen.r0 :=
  have hs := isExactCorrectionSplit_of_exists h
  ⟨hs.norm_massCLM_snd_le, hs.norm_representative_snd_le, hs.gradientNorm_snd_le⟩

/-- **Existence of the exact correction from ball corrections.** Let `Φⱼ` be even solenoidal
whole-space `H¹` fields weakly solving the linearized equation at the candidate with right sides
`fⱼ` (`hΦeq`), with the map-norm bounds of `g ↦ ∑ⱼ ⟪qⱼ, g⟫ Φⱼ` (`hmap`, `hsup`, `hgrad`). For
every `ρ ≥ 32` let the bounded-domain data on `B(0,ρ)` be the restrictions of the candidate
(`hb`, `hbdiv`) and of the finite-rank data (`hq`, `hφB`, `hD₂`, `hfB`), with the inclusion
`J ρ`, the reconstructions `R ρ`, `S ρ` and the profile form of the finite-rank correction theorem
(`hJ`, `hR`, `hS`, `hprofile`). If for every `ρ ≥ 32` the corrected profile equation on the ball
has a solution in the even sector with the radii `r₀`, `r₁` (`hball`, the conclusion of the
bounded-domain correction theorem), then a split of the exact correction exists. -/
theorem exists_isExactCorrectionSplit_of_ball {F : Type*} [Fintype F]
    (q : F → M) (Φ : F → H) (f : F → ℝ^3 → ℝ^3)
    (hΦ : ∀ j, Stationary.divergenceCLM (Φ j) = 0) (hΦe : ∀ j, Φ j ∈ evenSectorH1)
    (hΦeq : ∀ j φ, IsSolenoidalTestField φ → IsEvenAxisymmetric φ →
      ∫ x, ⟪Stationary.representative (Φ j) x,
        profileAdjoint frozenCandidate.cartesianVelocity φ x⟫ = ∫ x, ⟪f j x, φ x⟫)
    (hmap : ∀ g : M,
      ‖Stationary.massCLM (∑ j, ⟪q j, g⟫ • Φ j)‖ ≤ (Frozen.mapNorm : ℝ) * ‖g‖)
    (hsup : ∀ g : M, ∀ᵐ x ∂volume, ‖Stationary.representative (∑ j, ⟪q j, g⟫ • Φ j) x‖ ≤
      (Frozen.pointwiseMapNorm : ℝ) * ‖g‖)
    (hgrad : ∀ g : M, ∀ᵐ x ∂volume, gradientNorm (∑ j, ⟪q j, g⟫ • Φ j) x ≤
      (Frozen.gradientMapNorm : ℝ) * ‖g‖)
    (frozenB : ∀ ρ : ℝ, Fin 3 → W^{1,∞}(Metric.ball (0 : ℝ^3) ρ))
    (hb : ∀ ρ, 32 ≤ ρ → ∀ i, (((frozenB ρ i : WkpAmbientOn 3 1 ∞ (Metric.ball (0 : ℝ^3) ρ))
      (baseIndex 3 1) : DerivLp 3 ∞ (Metric.ball (0 : ℝ^3) ρ)) : ℝ^3 → ℝ) =ᵐ[domainMeasure 3
        (Metric.ball (0 : ℝ^3) ρ)] fun x ↦ frozenCandidate.cartesianVelocity x i)
    (hbdiv : ∀ ρ, 32 ≤ ρ → ∑ i, (frozenB ρ i : WkpAmbientOn 3 1 ∞ (Metric.ball (0 : ℝ^3) ρ))
      (singleDerivIndex 3 i) = 0)
    (J : ∀ ρ : ℝ, H¹₀(Metric.ball (0 : ℝ^3) ρ) →L[ℝ] DerivLp 3 4 (Metric.ball (0 : ℝ^3) ρ))
    (hJ : ∀ ρ, 32 ≤ ρ → ∀ u, (J ρ u : ℝ^3 → ℝ) =ᵐ[domainMeasure 3 (Metric.ball (0 : ℝ^3) ρ)]
      (baseCoordCLM u : ℝ^3 → ℝ))
    (R : ∀ ρ : ℝ, PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 4 (Metric.ball (0 : ℝ^3) ρ)) →L[ℝ]
      PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 4 (Metric.ball (0 : ℝ^3) ρ)))
    (S : ∀ ρ : ℝ, PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 4 (Metric.ball (0 : ℝ^3) ρ)) →L[ℝ]
      PiLp 2 (fun _ : Fin 3 × Fin 3 ↦ DerivLp 3 2 (Metric.ball (0 : ℝ^3) ρ)))
    (profileForm : ∀ ρ : ℝ, (Vb ρ) →L[ℝ] StrongDual ℝ (Vb ρ))
    (qB φB fB : ∀ ρ : ℝ, F → PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 (Metric.ball (0 : ℝ^3) ρ)))
    (D₂ : ∀ ρ : ℝ, F → PiLp 2 (fun _ : Fin 3 × Fin 3 ↦ DerivLp 3 2 (Metric.ball (0 : ℝ^3) ρ)))
    (hq : ∀ ρ, 32 ≤ ρ → ∀ j i, (qB ρ j i : ℝ^3 → ℝ) =ᵐ[domainMeasure 3
      (Metric.ball (0 : ℝ^3) ρ)] (q j i : ℝ^3 → ℝ))
    (hφB : ∀ ρ, 32 ≤ ρ → ∀ j i, (φB ρ j i : ℝ^3 → ℝ) =ᵐ[domainMeasure 3
      (Metric.ball (0 : ℝ^3) ρ)] fun x ↦ Stationary.representative (Φ j) x i)
    (hD₂ : ∀ ρ, 32 ≤ ρ → ∀ j k i, (D₂ ρ j (k, i) : ℝ^3 → ℝ) =ᵐ[domainMeasure 3
      (Metric.ball (0 : ℝ^3) ρ)] fun x ↦ Stationary.gradientRepresentative (Φ j) x k i)
    (hfB : ∀ ρ, 32 ≤ ρ → ∀ j i, (fB ρ j i : ℝ^3 → ℝ) =ᵐ[domainMeasure 3
      (Metric.ball (0 : ℝ^3) ρ)] fun x ↦ f j x i)
    (hR : ∀ ρ, 32 ≤ ρ → ∀ u ∈ evenSector ρ, ∀ i,
      (R ρ (solenoidalL4Embedding (J ρ) u) i : ℝ^3 → ℝ) =ᵐ[domainMeasure 3
        (Metric.ball (0 : ℝ^3) ρ)] ((solenoidalMassCoordinates u +
          ∑ j, ⟪qB ρ j, solenoidalMassCoordinates u⟫ • φB ρ j) i : ℝ^3 → ℝ))
    (hS : ∀ ρ, 32 ≤ ρ → ∀ u ∈ evenSector ρ, S ρ (solenoidalL4Embedding (J ρ) u) =
      ∑ j, ⟪qB ρ j, solenoidalMassCoordinates u⟫ • D₂ ρ j)
    (hprofile : ∀ ρ, 32 ≤ ρ → ∀ u v, profileForm ρ u v =
      similarityPrincipalForm Metric.isOpen_ball Metric.isBounded_ball (frozenB ρ) 0
        (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) (v : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) +
        ∑ j, ⟪qB ρ j, solenoidalMassCoordinates u⟫ * ⟪fB ρ j, solenoidalMassCoordinates v⟫)
    (hball : ∀ ρ (_hρ : 32 ≤ ρ), ∃ u ∈ evenSector ρ,
      ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ≤
        (Frozen.r0 : ℝ) ∧
      ‖ZeroBoundaryVectorSpace.gradient (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ≤
        (Frozen.r1 : ℝ) ∧
      ∀ v ∈ evenSector ρ, profileForm ρ u v +
        IncompressibleFlow.l4Convection (J ρ) (R ρ (solenoidalL4Embedding (J ρ) u))
          (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) (v : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) +
        ContinuousLinearMap.transportPairing (R ρ (solenoidalL4Embedding (J ρ) u))
          (S ρ (solenoidalL4Embedding (J ρ) u)) (solenoidalL4Embedding (J ρ) v) =
        -∫ x in Metric.ball (0 : ℝ^3) ρ, ⟪frozenStationaryResidual x,
          (ZeroBoundaryVectorSpace.toLp (v : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) :
            ℝ^3 → ℝ^3) x⟫) :
    ∃ w₁ w₂, IsExactCorrectionSplit w₁ w₂ := by
  have hc : Continuous frozenCandidate.cartesianVelocity :=
    frozenCandidate.locallyLipschitz_cartesianVelocity.continuous
  have hscale : 0 < frozenCandidate.scale := by rw [frozenCandidate_scale]; norm_num
  obtain ⟨w, hw, hw₀, hw₁, hwdiv, -, hweq⟩ := exists_weakProfileEquation_of_ball_corrections
    frozenCandidate.isEvenAxisymmetric_cartesianVelocity hc.aestronglyMeasurable
    ((continuous_norm.comp hc).pow 2).locallyIntegrable
    (fun φ hφ _ ↦ frozenCandidate.integral_weakProfileDensity_cartesianVelocity hscale hφ)
    q Φ f hΦ hΦe hΦeq 32 frozenB hb hbdiv J hJ R S profileForm qB φB fB D₂ hq hφB hD₂ hfB hR hS
    hprofile _ _ hball
  have hr (c : ℚ) (hc : 0 ≤ c) : (c : ℝ) * ‖Stationary.massCLM w‖ ≤ (c : ℝ) * Frozen.r0 :=
    mul_le_mul_of_nonneg_left hw₀ (by exact_mod_cast hc)
  refine ⟨w, finiteRankCorrection q Φ w, ⟨hwdiv,
    divergenceCLM_finiteRankCorrection hΦ w, hw, finiteRankCorrection_mem_evenSectorH1 hΦe w,
    hw₀, hw₁, ?_, ?_, ?_, hweq⟩⟩
  · rw [finiteRankCorrection_apply]
    exact (hmap _).trans (hr _ (by norm_num [Frozen.mapNorm]))
  · filter_upwards [hsup (Stationary.massCLM w)] with x hx
    rw [finiteRankCorrection_apply]
    exact hx.trans (hr _ (by norm_num [Frozen.pointwiseMapNorm]))
  · filter_upwards [hgrad (Stationary.massCLM w)] with x hx
    rw [finiteRankCorrection_apply]
    exact hx.trans (hr _ (by norm_num [Frozen.gradientMapNorm]))

/-! ### The correction of the frozen candidate from the profile certificates -/

open FiniteRank PDE

/-- The capture vectors `qⱼ = λ̄ⱼ⁻¹ Q ψ̄ⱼ` in whole-space scalar `L²` coordinates. -/
def evenCaptureCoordinates (j : Fin 19) : M :=
  Lp.restrictCoordinates univ (evenCaptureVector j)

/-- The right side `Q ψ̄ⱼ + r̃ⱼ` of the linearized equation of the finite-rank field `φⱼ`. -/
def evenFieldRhsL2 {N K : ℕ} (F : Fin 19 → DecayingCoefficients N K)
    (hF : ∀ j, 0 < (F j).scale) (j : Fin 19) : Lp (ℝ^3) 2 (volume : Measure (ℝ^3)) :=
  evenCompensatedEigenfunctionL2 j + evenFieldResidualL2 F hF j

/-- **Existence of the exact correction from the ball corrections of the certificates.** For
even finite-rank fields `F` of positive scale with the map-norm bounds of
`g ↦ ∑ⱼ ⟪qⱼ, g⟫ φⱼ` (`hmap`, `hsup`, `hgrad`, `φⱼ` the `H¹` velocities of the fields), if for every
`ρ ≥ 32` the corrected profile equation on `B(0,ρ)` with the forms of the finite-rank correction
of the frozen candidate has a solution in the even sector with the radii `r₀`, `r₁` (`hball`, the
conclusion of `exists_ball_correction_of_certificates`), then a split of the exact correction
exists. -/
theorem exists_isExactCorrectionSplit_of_ball_corrections {N K : ℕ}
    (F : Fin 19 → DecayingCoefficients N K) (hF : ∀ j, 0 < (F j).scale)
    (hmap : ∀ g : M, ‖Stationary.massCLM (∑ j, ⟪evenCaptureCoordinates j, g⟫ •
      (F j).velocityH1 (hF j))‖ ≤ (Frozen.mapNorm : ℝ) * ‖g‖)
    (hsup : ∀ g : M, ∀ᵐ x ∂volume, ‖Stationary.representative (∑ j,
      ⟪evenCaptureCoordinates j, g⟫ • (F j).velocityH1 (hF j)) x‖ ≤
        (Frozen.pointwiseMapNorm : ℝ) * ‖g‖)
    (hgrad : ∀ g : M, ∀ᵐ x ∂volume, gradientNorm (∑ j,
      ⟪evenCaptureCoordinates j, g⟫ • (F j).velocityH1 (hF j)) x ≤
        (Frozen.gradientMapNorm : ℝ) * ‖g‖)
    (hball : ∀ ρ (_hρ : 32 ≤ ρ), ∃ u ∈ evenSector ρ,
      ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ≤
        (Frozen.r0 : ℝ) ∧
      ‖ZeroBoundaryVectorSpace.gradient (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ≤
        (Frozen.r1 : ℝ) ∧
      ∀ v ∈ evenSector ρ,
        profileForm F hF ρ u v +
          IncompressibleFlow.l4Convection (ballL4Inclusion ρ)
            (ballAdvectingField F ρ (solenoidalL4Embedding (ballL4Inclusion ρ) u))
            (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) (v : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) +
          ContinuousLinearMap.transportPairing
            (ballAdvectingField F ρ (solenoidalL4Embedding (ballL4Inclusion ρ) u))
            (ballCorrectionGradient F ρ (solenoidalL4Embedding (ballL4Inclusion ρ) u))
            (solenoidalL4Embedding (ballL4Inclusion ρ) v) =
          -∫ x in Metric.ball (0 : ℝ^3) ρ, ⟪frozenStationaryResidual x,
            (ZeroBoundaryVectorSpace.toLp (v : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) :
              ℝ^3 → ℝ^3) x⟫) :
    ∃ w₁ w₂, IsExactCorrectionSplit w₁ w₂ := by
  have hcap (j : Fin 19) (i : Fin 3) : (evenCaptureCoordinates j i : ℝ^3 → ℝ) =ᵐ[volume]
      fun x ↦ evenCaptureVector j x i := by
    have h := Lp.restrictCoordinates_apply_ae univ (evenCaptureVector j) i
    filter_upwards [(ae_restrict_iff' MeasurableSet.univ).mp h] with x hx
    exact hx (mem_univ x)
  have hrhs (j : Fin 19) : ∀ᵐ x ∂volume, evenFieldRhsL2 F hF j x =
      evenCompensatedEigenfunction j x + evenFieldResidual F j x := by
    filter_upwards [Lp.coeFn_add (evenCompensatedEigenfunctionL2 j) (evenFieldResidualL2 F hF j),
      (memLp_evenCompensatedEigenfunction j 2).coeFn_toLp,
      (memLp_two_evenFieldResidual F j (hF j)).coeFn_toLp] with x h1 h2 h3
    rw [evenFieldRhsL2, h1, Pi.add_apply, evenCompensatedEigenfunctionL2, evenFieldResidualL2,
      h2, h3]
  refine exists_isExactCorrectionSplit_of_ball evenCaptureCoordinates
    (fun j ↦ (F j).velocityH1 (hF j))
    (fun j x ↦ evenCompensatedEigenfunction j x + evenFieldResidual F j x)
    (fun j ↦ (F j).divergenceCLM_velocityH1 (hF j))
    (fun j ↦ (F j).velocityH1_mem_evenSectorH1 (hF j)) (fun j φ hφ _ ↦ ?_) hmap hsup hgrad
    (fun ρ ↦ frozenVelocityCoefficient Metric.isOpen_ball Metric.isBounded_ball)
    (fun ρ _ i ↦ frozenVelocityCoefficient_base_ae _ _ i)
    (fun ρ _ ↦ sum_frozenVelocityCoefficient_deriv _ _) ballL4Inclusion
    (fun ρ _ ↦ h10L4Inclusion_ae (by norm_num) (by norm_num) Metric.isOpen_ball
      Metric.isBounded_ball)
    (ballAdvectingField F) (ballCorrectionGradient F) (profileForm F hF) ballCaptureCoordinates
    (fun ρ ↦ ballFieldCoordinates F ρ 2)
    (fun ρ j ↦ Lp.restrictCoordinates (Metric.ball (0 : ℝ^3) ρ) (evenFieldRhsL2 F hF j))
    (fun ρ ↦ ballFieldGradient F ρ 2) (fun ρ _ j i ↦ ?_) (fun ρ _ j i ↦ ?_)
    (fun ρ _ j k i ↦ ?_) (fun ρ _ j i ↦ ?_)
    (fun ρ _ u _ i ↦ (ballAdvectingField_solenoidalL4Embedding_ae F ρ u i).trans
      (solenoidalMassCoordinates_add_sum_ae F ρ u i).symm)
    (fun ρ _ u _ ↦ by
      rw [ballCorrectionGradient_apply]
      simp only [ballCapturePairing_solenoidalL4Embedding])
    (fun ρ _ u v ↦ ?_) hball
  · -- the weak linearized equation of the fields
    rw [(F j).integral_inner_profileAdjoint frozenCandidate frozenCandidate_scale_pos (hF j)
      ((F j).representative_velocityH1_ae (hF j)) hφ]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [evenFieldResidual]
    congr 1
    abel
  · -- the capture vectors
    filter_upwards [Lp.restrictCoordinates_apply_ae _ (evenCaptureVector j) i,
      ae_restrict_of_ae (hcap j i)] with x h1 h2
    exact h1.trans h2.symm
  · -- the field coordinates
    filter_upwards [ballFieldCoordinates_ae F ρ 2 j i,
      ae_restrict_of_ae ((F j).representative_velocityH1_ae (hF j))] with x h1 h2
    rw [h1, h2]
  · -- the field gradients
    filter_upwards [ballFieldGradient_ae F ρ 2 j (k, i),
      ae_restrict_of_ae ((F j).gradientRepresentative_velocityH1_ae (hF j) k i),
      ae_restrict_of_ae (volume.ae_ne (0 : ℝ^3))] with x h1 h2 hx
    rw [h1, h2, ← partialDeriv_apply i k ((F j).differentiableAt_cartesianVelocity hx)]
    rfl
  · -- the right sides
    filter_upwards [Lp.restrictCoordinates_apply_ae _ (evenFieldRhsL2 F hF j) i,
      ae_restrict_of_ae (hrhs j)] with x h1 h2
    rw [h1, h2]
  · -- the profile form
    rw [profileForm_apply_eq_ballPairing]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_ballCaptureCoordinates_eq_ballPairing, Lp.inner_restrictCoordinates,
      euclideanTupleIsometry_solenoidalMassCoordinates, ← ballPairing_apply, evenFieldRhsL2]

/-- **Existence of the exact correction from the profile certificates.** For even finite-rank
fields `F` of positive scale satisfying the profile certificates and the map-norm bounds of
`g ↦ ∑ⱼ ⟪qⱼ, g⟫ φⱼ`, a split of the exact correction exists. -/
theorem exists_isExactCorrectionSplit_of_certificates {N K : ℕ}
    (F : Fin 19 → DecayingCoefficients N K) (hF : ∀ j, 0 < (F j).scale)
    (h : ProfileCertificates F)
    (hmap : ∀ g : M, ‖Stationary.massCLM (∑ j, ⟪evenCaptureCoordinates j, g⟫ •
      (F j).velocityH1 (hF j))‖ ≤ (Frozen.mapNorm : ℝ) * ‖g‖)
    (hsup : ∀ g : M, ∀ᵐ x ∂volume, ‖Stationary.representative (∑ j,
      ⟪evenCaptureCoordinates j, g⟫ • (F j).velocityH1 (hF j)) x‖ ≤
        (Frozen.pointwiseMapNorm : ℝ) * ‖g‖)
    (hgrad : ∀ g : M, ∀ᵐ x ∂volume, gradientNorm (∑ j,
      ⟪evenCaptureCoordinates j, g⟫ • (F j).velocityH1 (hF j)) x ≤
        (Frozen.gradientMapNorm : ℝ) * ‖g‖) :
    ∃ w₁ w₂, IsExactCorrectionSplit w₁ w₂ :=
  exists_isExactCorrectionSplit_of_ball_corrections F hF hmap hsup hgrad
    (exists_ball_correction_of_certificates F hF h)

/-- The exact profile is the smooth reference field plus a whole-space `H¹` velocity: the
correction plus the solenoidal `H¹` difference of the candidate and the reference field. -/
theorem exists_exactProfile_ae_eq_referenceField_add :
    ∃ w₀ : H, Stationary.divergenceCLM w₀ = 0 ∧
      exactProfile =ᵐ[volume] referenceField +
        Stationary.representative (exactCorrection + w₀) := by
  obtain ⟨w₀, hw₀, hrep⟩ := exists_solenoidal_H1_cartesianVelocity_sub_referenceField
  refine ⟨w₀, hw₀, ?_⟩
  filter_upwards [hrep, Stationary.representative_add_ae exactCorrection w₀] with x hx hsum
  simp only [exactProfile, Pi.add_apply, hsum, hx]
  abel

/-- The near field of the exact profile, `Ũ - (1 - χ) |ξ|⁻¹ A` with `χ = unitCutoff` and `A`
the angular datum, is square integrable. This holds for every whole-space `H¹` correction. -/
theorem exactProfile_nearField_memLp :
    MemLp (fun ξ ↦ exactProfile ξ - (1 - unitCutoff ξ) • (‖ξ‖⁻¹ • angularDatum ξ)) 2 volume := by
  have hc : MemLp (fun x ↦ frozenCandidate.cartesianVelocity x - referenceField x) 2 volume :=
    (frozenCandidate.locallyLipschitz_cartesianVelocity.continuous.sub
      contDiff_referenceField.continuous).memLp_of_hasCompactSupport
      hasCompactSupport_cartesianVelocity_sub_referenceField
  refine ((hc.add (Stationary.memLp_representative exactCorrection)).add
    memLp_two_referenceField_sub_farField).ae_eq (Eventually.of_forall fun x ↦ ?_)
  simp only [exactProfile, Pi.add_apply]
  abel

end NavierStokes.Nonuniqueness
