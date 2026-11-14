/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.OddCaptureCertificate
public import NavierStokes.Nonuniqueness.Ball.SectorRestriction
public import NavierStokes.Nonuniqueness.Ball.TrialTail
public import NavierStokes.Nonuniqueness.Ball.MassMatrix
import NavierStokes.Nonuniqueness.Ball.RootBasisParameters
public import PDE.Fluid.NavierStokes.SimilarityPrincipal

/-!
# The odd capture estimate on balls and the energy capture `1 - θ`

For `ρ ≥ 32` and every field `h` of the odd sector `Nonuniqueness.oddSector ρ` of
`H¹₀(B(0, ρ))³`,

```text
∫_{B(0,ρ)} ⟪Q h, h⟫ - ∑ⱼ (∫_{B(0,ρ)} ⟪h, Q ψ̄ⱼ⟫)² / λ̃ⱼ ≤ M₁ ‖∇h‖² + M₂ ‖h‖²
```

with the `25` odd approximate eigenfunctions `ψ̄_j`, the capture eigenvalues
`λ̃_j = (1 - κ) λ̄_j` (`κ = 2⁻¹²`) and the frozen
`M₁ = K₅ + K₆ / (1 - ε₄²) ≈ 0.9059`,
`M₂ = η₂ M₁ + ε₃ p₀ / (1 - ε₃) ≈ 0.00453` (`odd_capture_of_certificates`), given the finite
certificates `OddCaptureCertificate`. The trial family is the `1260` odd basis functions: `e_z`, the
weak eigenfunction of eigenvalue `0`, and the `1259` odd modes below the cut `100`.

With the fluid compensation `-η₁ ≤ Q + sym ∇Ū` (`η₁ = 199/1000`) for a divergence-free
`W^{1,∞}` background `b`, the coercive principal form `⟨-L_Ū h, h⟩` of the similarity operator
(`similarityPrincipalForm` with zero compensation) satisfies the energy capture
`(1 - θ)(‖∇h‖² + c ‖h‖²) ≤ ⟨-L_Ū h, h⟩ + ∑ⱼ (∫ ⟪Qψ̄ⱼ, h⟫)² / λ̃ⱼ` with `1 - θ = 1 - M₁` and
`c = 493/1000` (`odd_E_capture_of_certificates`): the lower bound
`similarityPrincipalForm_lower_bound` for the compensated form, minus `∫ ⟪Q h, h⟫`, plus the odd
capture estimate, and the frozen inequality `(1 - θ) c ≤ 1/4 - η₁ - M₂`. As in the even sector the
compensation is the published `Q`; the shift `δ_Q` exceeds the slack of `(1 - θ) c`.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v2](https://arxiv.org/abs/2509.25116v2).
  The proof of Lemma 3 in Appendix B (the bound of `I₁ + I₂`) and equation (4.20), in the sector
  of `v`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open MeasureTheory Metric PDE.Fluid.Stokes.Ball NavierStokes.SpectralProfile SobolevSpace
  SobolevSpace.GraphSpace
open scoped Sobolev RealInnerProductSpace ENNReal

/-- Every odd coordinate is at a root of its boundary function; the zero mode at `α = 0`. -/
theorem boundaryFunction_oddRoot (k : Fin 1260) :
    boundaryFunction (oddMode k).kind (oddMode k).degree (oddRoot k) = 0 := by
  by_cases hk : k = 0
  · subst hk
    rw [oddRoot_zero, oddMode_zero]
    exact boundaryFunction_meridional_one_zero
  · exact (oddRoot_spec hk).2

/-- The value of an odd trial field is its basis function. -/
theorem sectorValue_oddBasisField_ae (k : Fin 1260) :
    (sectorValue true (oddBasisField k) : ℝ^3 → ℝ^3)
      =ᵐ[volume.restrict (ball (0 : ℝ^3) 32)] oddTrialFunction k :=
  vectorWkpValueCLM_smoothH1Field 32
    (besselBasis_contDiff 32 (oddMode k).kind (oddMode k).degree (oddRoot k))

/-- The energy pairing with an odd trial field: a weak eigenfunction with eigenvalue
`(α_k / 32)²`, including `e_z` with eigenvalue `0`. -/
theorem sectorEnergyForm_oddBasisField_eq (f : sectorSubmodule 32 true) (k : Fin 1260) :
    sectorEnergyForm 32 Frozen.eta2 true f (oddBasisField k) =
      ((oddRoot k / 32) ^ 2 + Frozen.eta2) *
        ∫ x in ball (0 : ℝ^3) 32, ⟪sectorValue true f x, oddTrialFunction k x⟫ := by
  by_cases hk : k = 0
  · subst hk
    rw [sectorEnergyForm_oddBasisField_zero, energyPairing_zeroMode, oddRoot_zero]
    have h : oddTrialFunction 0 = zeroMode := by
      rw [oddTrialFunction, oddRoot_zero, oddBasisFunction_zero]
    rw [h, show ((0 : ℝ) / 32) ^ 2 + Frozen.eta2 = Frozen.eta2 by norm_num]
    rfl
  rw [sectorEnergyForm_oddBasisField f hk, energyPairing_mode (by norm_num) (oddRoot_spec hk).2 _
    (mem_sectorSubmodule_iff.mp f.2).1]
  have h : ∫ x in ball (0 : ℝ^3) 32, ⟪sectorValue true f x, oddTrialFunction k x⟫ =
      oddBasisScale k * ∫ x in ball (0 : ℝ^3) 32, ⟪vectorWkpValueCLM (ballFieldsCLM 32 f) x,
        mode 32 (oddMode k).kind (oddMode k).degree (oddRoot k) x⟫ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [oddTrialFunction, oddBasisFunction_oddRoot hk, Pi.smul_apply,
      real_inner_smul_right]
    rfl
  rw [h]
  ring

/-- The odd basis functions at distinct coordinates are orthogonal on `B(0, 32)`. -/
theorem ballMassMatrix_oddTrialFunction_eq_zero {k l : Fin 1260} (h : k ≠ l) :
    ballMassMatrix oddTrialFunction k l = 0 := by
  have h0 : ∀ k : Fin 1260, 0 ≤ oddRoot k := fun k ↦ by
    by_cases hk : k = 0
    · rw [hk, oddRoot_zero]
    · exact (oddRoot_pos hk).le
  rw [ballMassMatrix, Matrix.of_apply]
  exact integral_inner_besselBasis_eq_zero (by norm_num) (basisParameters_oddRoot k)
    (basisParameters_oddRoot l) (boundaryFunction_oddRoot k) (boundaryFunction_oddRoot l) (h0 k)
    (h0 l) fun he ↦ h (oddRoot_injective he)

/-- The odd trial fields form a trial family of ball modes. -/
theorem isBallTrialFamily_odd : IsBallTrialFamily oddBasisField oddTrialFunction oddRoot where
  value := sectorValue_oddBasisField_ae
  energy := sectorEnergyForm_oddBasisField_eq
  orthogonal _ _ h := ballMassMatrix_oddTrialFunction_eq_zero h
  tail f hf := odd_tail_bound (by norm_num [Frozen.eta2]) f hf

/-- The frozen odd capture constant in the form of the finite-rank capture lemma. -/
theorem cast_m1Odd : (Frozen.m1Odd : ℝ) =
    Frozen.k5 + (Frozen.k6Odd : ℝ) / (1 - (Frozen.eps4Odd : ℝ) ^ 2) := by
  push_cast [Frozen.m1Odd]
  ring

/-- The frozen odd mass constant in the form of the finite-rank capture lemma. -/
theorem cast_m2Odd : (Frozen.m2Odd : ℝ) =
    (Frozen.eta2 : ℝ) * (Frozen.k5 + (Frozen.k6Odd : ℝ) / (1 - (Frozen.eps4Odd : ℝ) ^ 2)) +
      (Frozen.eps3 : ℝ) * Frozen.p0Odd / (1 - (Frozen.eps3 : ℝ)) := by
  push_cast [Frozen.m2Odd, Frozen.m1Odd]
  ring

/-- The odd capture constants are nonnegative, `M₁ < 1`, and `1 - θ = 1 - M₁`. -/
theorem m1Odd_mem : 0 ≤ Frozen.m1Odd ∧ Frozen.m1Odd < 1 ∧ 0 ≤ Frozen.m2Odd ∧
    Frozen.oddCapture = 1 - Frozen.m1Odd := by
  refine ⟨?_, ?_, ?_, rfl⟩ <;>
  norm_num [Frozen.m1Odd, Frozen.m2Odd, Frozen.k5, Frozen.lambdaQ, Frozen.deltaQ, Frozen.eta2,
    Frozen.besselCut, Frozen.ballRadius, Frozen.k6Odd, Frozen.eps4Odd, Frozen.eps3, Frozen.p0Odd]

/-- **The odd capture estimate on `B(0, 32)`** from the finite certificates: on the odd sector
subspace of `H¹(B(0, 32))³`,
`∫ ⟪Q f, f⟫ - ∑ⱼ (∫ ⟪f, Q ψ̄ⱼ⟫)² / λ̃ⱼ ≤ M₁ ‖∇f‖² + M₂ ‖f‖²`. -/
theorem odd_ball_capture_of_certificates [OddCaptureCertificate]
    (f : sectorSubmodule 32 true) :
    (∫ x in ball (0 : ℝ^3) 32,
        ⟪publishedCompensation.cartesianOperator x (sectorValue true f x),
          sectorValue true f x⟫) -
      ∑ j : Fin 25, (∫ x in ball (0 : ℝ^3) 32, ⟪sectorValue true f x,
        publishedCompensation.cartesianOperator x (oddApproximateEigenfunction j x)⟫) ^ 2 /
          oddCaptureEigenvalue j ≤
      Frozen.m1Odd * ‖sectorGradient true f‖ ^ 2 + Frozen.m2Odd * ‖sectorValue true f‖ ^ 2 := by
  have hμmax : ∀ j, oddCaptureEigenvalue j ≤ Frozen.eigenvalueMaxOdd := fun j ↦ by
    exact (oddCaptureEigenvalue_le j).trans_eq (by norm_num [Frozen.eigenvalueMaxOdd])
  have h := sector_capture_of_matrices isBallTrialFamily_odd oddCaptureCoefficients
    oddCaptureEigenvalue oddApproximateEigenfunction oddApproximateEigenfunction_eq_sum
    (K₆ := Frozen.k6Odd) (ε₃ := Frozen.eps3) (ε₄ := Frozen.eps4Odd) (g := Frozen.gramOdd)
    (μmax := Frozen.eigenvalueMaxOdd) (p₀ := Frozen.p0Odd)
    oddCaptureEigenvalue_pos hμmax
    (by norm_num [Frozen.eigenvalueMaxOdd])
    (by exact_mod_cast Frozen.eigenvalueMaxOdd_mul_gramOdd_le)
    (by norm_num [Frozen.k6Odd]) (by norm_num [Frozen.eps3]) (by norm_num [Frozen.eps3])
    (by norm_num [Frozen.eps4Odd]) (by norm_num [Frozen.gramOdd])
    OddCaptureCertificate.k6 OddCaptureCertificate.eps3 OddCaptureCertificate.eps4
    OddCaptureCertificate.gram f
  rw [cast_m1Odd, cast_m2Odd]
  exact h

/-- **The odd capture estimate on balls** (the bound of `I₁ + I₂` in the proof of HWY Lemma 3,
odd sector), conditional on the finite certificates `OddCaptureCertificate`. For `ρ ≥ 32` and
`h` in the odd sector of `H¹₀(B(0, ρ))³`,
`∫ ⟪Q h, h⟫ - ∑ⱼ (∫ ⟪h, Q ψ̄ⱼ⟫)² / λ̃ⱼ ≤ M₁ ‖∇h‖² + M₂ ‖h‖²` over `B(0, ρ)`, with the published
compensation `Q`, the `25` odd approximate eigenpairs and the frozen
`M₁ = K₅ + K₆ / (1 - ε₄²)`, `M₂ = η₂ M₁ + ε₃ p₀ / (1 - ε₃)`. -/
theorem odd_capture_of_certificates [OddCaptureCertificate] (ρ : ℝ) (hρ : 32 ≤ ρ)
    (h : Nonuniqueness.oddSector ρ) :
    (∫ x in ball (0 : ℝ^3) ρ, ⟪publishedCompensation.cartesianOperator x
        (ZeroBoundaryVectorSpace.toLp (h : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3)) x),
        ZeroBoundaryVectorSpace.toLp (h : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3)) x⟫) -
      ∑ j : Fin 25, (∫ x in ball (0 : ℝ^3) ρ,
        ⟪ZeroBoundaryVectorSpace.toLp (h : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3)) x,
          publishedCompensation.cartesianOperator x (oddApproximateEigenfunction j x)⟫) ^ 2 /
          oddCaptureEigenvalue j ≤
      Frozen.m1Odd * ‖ZeroBoundaryVectorSpace.gradient (h : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 +
        Frozen.m2Odd * ‖ZeroBoundaryVectorSpace.toLp (h : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 := by
  obtain ⟨h1, -, h2, -⟩ := m1Odd_mem
  exact capture_of_sectorSubmodule_capture hρ oddApproximateEigenfunction
    oddCaptureEigenvalue (by exact_mod_cast h1) (by exact_mod_cast h2)
    odd_ball_capture_of_certificates _ (LinearMap.mem_ker.mp h.1.2)
    (Symmetry.isInSector_true_iff.mpr h.2)

/-! ### The energy capture `1 - θ` of the coercive principal form -/

/-- The compensation multipliers pair a zero-boundary field with itself as the compensation
integral `∫_Ω ⟪Q U, U⟫`. -/
theorem sum_inner_cartesianMultiplier_smul_eq_integral {M L : ℕ}
    (Q : CompensationCoefficients M L) {Ω : Set (ℝ^3)} (U : H¹₀(Ω; ℝ^3)) :
    ∑ k, ∑ j, ⟪Q.cartesianMultiplier Ω k j • baseCoordCLM (U j), baseCoordCLM (U k)⟫ =
      ∫ x in Ω, ⟪Q.cartesianOperator x (ZeroBoundaryVectorSpace.toLp U x),
        ZeroBoundaryVectorSpace.toLp U x⟫ := by
  have hint (k j : Fin 3) : Integrable (fun x ↦
      ⟪(Q.cartesianMultiplier Ω k j • baseCoordCLM (U j) : DerivLp 3 2 Ω) x,
        baseCoordCLM (U k) x⟫) (domainMeasure 3 Ω) :=
    L2.integrable_inner _ _
  have hmul : ∀ᵐ x ∂(domainMeasure 3 Ω), ∀ k j,
      (Q.cartesianMultiplier Ω k j • baseCoordCLM (U j) : DerivLp 3 2 Ω) x =
        Q.cartesianEntry k j x * ZeroBoundaryVectorSpace.toLp U x j := by
    refine ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun j ↦ ?_
    filter_upwards [Lp.coeFn_lpSMul (r := (2 : ℝ≥0∞)) (Q.cartesianMultiplier Ω k j)
      (baseCoordCLM (U j)), Q.cartesianMultiplier_ae Ω k j,
      ZeroBoundaryVectorSpace.toLp_apply_ae U] with x h1 h2 h3
    rw [h1, Pi.smul_apply', smul_eq_mul, h2, h3]
  have hsum : ∫ x in Ω, ⟪Q.cartesianOperator x (ZeroBoundaryVectorSpace.toLp U x),
      ZeroBoundaryVectorSpace.toLp U x⟫ = ∫ x in Ω, ∑ k, ∑ j,
        ⟪(Q.cartesianMultiplier Ω k j • baseCoordCLM (U j) : DerivLp 3 2 Ω) x,
          baseCoordCLM (U k) x⟫ := by
    refine integral_congr_ae ?_
    filter_upwards [hmul, ZeroBoundaryVectorSpace.toLp_apply_ae U] with x h1 h2
    rw [CompensationCoefficients.inner_cartesianOperator_eq_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [h1, ← h2 k, Real.inner_apply]
  rw [hsum, integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun j _ ↦ hint k j]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint k j]
  exact Finset.sum_congr rfl fun j _ ↦ L2.inner_def _ _

/-- The compensated principal form is the coercive principal form plus the compensation
integral. -/
theorem similarityPrincipalForm_cartesianMultiplier {ρ : ℝ}
    (b : Fin 3 → W^{1,∞}(ball (0 : ℝ^3) ρ)) (U : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3)) :
    similarityPrincipalForm isOpen_ball isBounded_ball b
        (publishedCompensation.cartesianMultiplier (ball (0 : ℝ^3) ρ)) U U =
      similarityPrincipalForm isOpen_ball isBounded_ball b 0 U U +
        ∫ x in ball (0 : ℝ^3) ρ, ⟪publishedCompensation.cartesianOperator x
          (ZeroBoundaryVectorSpace.toLp U x), ZeroBoundaryVectorSpace.toLp U x⟫ := by
  rw [similarityPrincipalForm_apply, similarityPrincipalForm_apply,
    ← sum_inner_cartesianMultiplier_smul_eq_integral]
  simp only [Pi.zero_apply, add_zero, Lp.smul_add, inner_add_left, Finset.sum_add_distrib]
  ring

/-- **The energy capture of the odd sector** (the odd-sector analogue of HWY (4.20), without the
residual term), conditional on the finite certificates `OddCaptureCertificate` and on the fluid
compensation inequality for a divergence-free background `b ∈ W^{1,∞}(B(0, ρ))³`:
`-η₁ ≤ ∇b + Q` almost everywhere with `η₁ = 199/1000`. For `ρ ≥ 32` and `h` in the odd sector of
`H¹₀(B(0, ρ))³`, with `1 - θ = 1 - M₁` and `c = 493/1000`,
`(1 - θ)(‖∇h‖² + c ‖h‖²) ≤ ⟨-L_b h, h⟩ + ∑ⱼ (∫ ⟪Qψ̄ⱼ, h⟫)² / λ̃ⱼ`, where `⟨-L_b h, h⟩` is the
principal similarity form with background `b` and zero compensation (the coercive sign). -/
theorem odd_E_capture_of_certificates [OddCaptureCertificate] (ρ : ℝ) (hρ : 32 ≤ ρ)
    (b : Fin 3 → W^{1,∞}(ball (0 : ℝ^3) ρ))
    (hdiv : ∑ i, (b i : WkpAmbientOn 3 1 ∞ (ball (0 : ℝ^3) ρ)) (singleDerivIndex 3 i) = 0)
    (hcomp : ∀ᵐ x ∂domainMeasure 3 (ball (0 : ℝ^3) ρ), ∀ w : Fin 3 → ℝ,
      -(199 / 1000 : ℝ) * ∑ k, w k ^ 2 ≤
        ∑ k, ∑ j, ((b k : WkpAmbientOn 3 1 ∞ (ball (0 : ℝ^3) ρ)) (singleDerivIndex 3 j) +
          publishedCompensation.cartesianMultiplier (ball (0 : ℝ^3) ρ) k j) x * w j * w k)
    (h : Nonuniqueness.oddSector ρ) :
    (Frozen.oddCapture : ℝ) *
        (‖ZeroBoundaryVectorSpace.gradient (h : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 +
          Frozen.energyWeight *
            ‖ZeroBoundaryVectorSpace.toLp (h : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2) ≤
      similarityPrincipalForm isOpen_ball isBounded_ball b 0
          (h : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3)) (h : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3)) +
        ∑ j : Fin 25, (∫ x in ball (0 : ℝ^3) ρ,
          ⟪publishedCompensation.cartesianOperator x (oddApproximateEigenfunction j x),
            ZeroBoundaryVectorSpace.toLp (h : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3)) x⟫) ^ 2 /
            oddCaptureEigenvalue j := by
  set U : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3) := ↑↑h with hU
  have hlow := similarityPrincipalForm_lower_bound isOpen_ball isBounded_ball b
    (publishedCompensation.cartesianMultiplier (ball (0 : ℝ^3) ρ)) (199 / 1000) hdiv hcomp U
  rw [similarityPrincipalForm_cartesianMultiplier] at hlow
  have hcap := odd_capture_of_certificates ρ hρ h
  have hfun : ∀ j : Fin 25, ∫ x in ball (0 : ℝ^3) ρ,
      ⟪publishedCompensation.cartesianOperator x (oddApproximateEigenfunction j x),
        ZeroBoundaryVectorSpace.toLp U x⟫ = ∫ x in ball (0 : ℝ^3) ρ,
      ⟪ZeroBoundaryVectorSpace.toLp U x,
        publishedCompensation.cartesianOperator x (oddApproximateEigenfunction j x)⟫ :=
    fun j ↦ integral_congr_ae (Filter.Eventually.of_forall fun x ↦ real_inner_comm _ _)
  simp only [hfun]
  have hθ : (Frozen.oddCapture : ℝ) = 1 - Frozen.m1Odd := by
    rw [m1Odd_mem.2.2.2]
    push_cast
    ring
  have hweight : (Frozen.oddCapture : ℝ) * Frozen.energyWeight ≤
      1 / 4 - 199 / 1000 - Frozen.m2Odd := by
    have h := Frozen.oddCapture_mul_energyWeight_le
    have h' : ((Frozen.oddCapture * Frozen.energyWeight : ℚ) : ℝ) ≤
        ((1 / 4 - Frozen.eta1 - Frozen.m2Odd : ℚ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    have he : (Frozen.eta1 : ℝ) = 199 / 1000 := by norm_num [Frozen.eta1]
    rw [he] at h'
    exact h'
  have hmass := mul_le_mul_of_nonneg_right hweight
    (sq_nonneg ‖ZeroBoundaryVectorSpace.toLp U‖)
  have hn : (((3 : ℕ) : ℝ) - 2) / 4 - 199 / 1000 = 1 / 4 - 199 / 1000 := by norm_num
  rw [hn] at hlow
  rw [hθ] at hmass ⊢
  have hexp : (1 - (Frozen.m1Odd : ℝ)) * (‖ZeroBoundaryVectorSpace.gradient U‖ ^ 2 +
      Frozen.energyWeight * ‖ZeroBoundaryVectorSpace.toLp U‖ ^ 2) =
      ‖ZeroBoundaryVectorSpace.gradient U‖ ^ 2 -
        Frozen.m1Odd * ‖ZeroBoundaryVectorSpace.gradient U‖ ^ 2 +
        (1 - (Frozen.m1Odd : ℝ)) * Frozen.energyWeight * ‖ZeroBoundaryVectorSpace.toLp U‖ ^ 2 := by
    ring
  rw [hexp]
  linarith [hlow, hcap, hmass]

end NavierStokes.Nonuniqueness.Ball
