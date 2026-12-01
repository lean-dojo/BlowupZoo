/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.OddCapture
public import NavierStokes.Nonuniqueness.Correction.FrozenCoefficients
public import NavierStokes.Nonuniqueness.Eigenvalue.Coordinates
public import NavierStokes.Nonuniqueness.Profile.FarField
public import PDE.Fluid.NavierStokes.Selfsimilar.GraphSolution
public import PDE.Fluid.NavierStokes.Selfsimilar.GraphWeakForm
public import PDE.Fluid.NavierStokes.Selfsimilar.GraphWeighted
public import PDE.Fluid.NavierStokes.Nonuniqueness.BallCorrection
public import PDE.Fluid.NavierStokes.Nonuniqueness.ClassicalEigen

/-!
# The odd capture estimate on the graph domain of the linearization at the frozen candidate

The frozen candidate `Ū` is bounded, so its components define `L∞` coefficients
`frozenLinfty` of the weak linearization `L_Ū`
(`NavierStokes.Selfsimilar.DilationTestSpace.linearization`) on the closed span of any space of
solenoidal test fields. On a test field supported in `B(0, ρ)` the tested linearization `⟨L_Ū φ, φ⟩`
is the principal similarity form of the ball with background `Ū` and zero compensation
(`linearization_point_eq_similarityPrincipalForm`): both are the pairing of `φ` with the adjoint of
the linearization. The odd capture estimate of the ball (`odd_E_capture_of_certificates`) therefore
gives, on the odd test fields and in the energy norm `‖∇h‖² + c ‖h‖²` with `c = 493/1000`,

`(1 - θ) ‖h‖² ≤ ⟨L_Ū h, h⟩ + ‖ℓ h‖²`,

with the coordinates `ℓ` of the determinant route (`capture_weightedPoint`). By density it holds
on the whole weighted graph domain (`capture_weightedGraphDomain`), and the coercive problems
`L_Ū h + ℓ†ℓ h + μ J h = f`, `μ ≥ 0`, are solvable there
(`exists_weightedLinearization_add_eq`). These are the capture and solvability hypotheses of the
finite-rank determinant criterion.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set SobolevSpace SobolevSpace.GraphSpace
open PDE.Analysis.Operator
open NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.Ball
open scoped ENNReal Sobolev RealInnerProductSpace ContDiff

namespace NavierStokes.Nonuniqueness.Eigenvalue

open NavierStokes.Selfsimilar NavierStokes.Stationary NavierStokes.Nonuniqueness
  NavierStokes.Symmetry

set_option linter.missingDocs true

/-! ### The frozen candidate as an `L∞` coefficient -/

/-- The components of the frozen candidate are essentially bounded. -/
theorem memLp_top_frozenCandidate_component (i : Fin 3) :
    MemLp (fun x ↦ frozenCandidate.cartesianVelocity x i) ∞ (domainMeasure 3 univ) := by
  obtain ⟨C, hC⟩ := (frozenCandidate.baseFieldBounds frozenCandidate_scale_pos).bound
  exact memLp_top_of_bound
    (locallyLipschitz_frozenCandidate_component i).continuous.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x ↦ (PiLp.norm_apply_le _ i).trans (hC x))

/-- The frozen candidate as `L∞` coefficients of the weak linearization. -/
def frozenLinfty (i : Fin 3) : DerivLp 3 ∞ univ :=
  (memLp_top_frozenCandidate_component i).toLp _

/-- The coefficients are the components of the frozen candidate almost everywhere. -/
theorem frozenLinfty_ae (i : Fin 3) :
    (frozenLinfty i : ℝ^3 → ℝ) =ᵐ[volume] fun x ↦ frozenCandidate.cartesianVelocity x i := by
  have h := (memLp_top_frozenCandidate_component i).coeFn_toLp
  simp only [domainMeasure, Measure.restrict_univ] at h
  exact h

/-! ### Test fields -/

/-- The zero extension of a test field supported in a ball is its `H¹` field. -/
theorem zeroExtendBall_ballTestField {φ : ℝ^3 → ℝ^3} {ρ : ℝ} (hφ : IsSolenoidalTestField φ)
    (hsupp : tsupport φ ⊆ ball 0 ρ) :
    zeroExtendBall ρ (ballTestField hφ hsupp) = testFieldH1 φ hφ.1 hφ.2.1 := by
  refine eq_of_representative_ae ?_
  have h := ballField_ballTest hφ hsupp
  exact ((representative_zeroExtendBall ρ _).trans h).trans
    (representative_testFieldH1_ae hφ.1 hφ.2.1).symm

/-- The frozen candidate satisfies the hypotheses of the classical identities: it is
continuous, `C¹` and divergence free off the origin, with locally integrable partials. -/
theorem frozenCandidate_classical :
    Continuous frozenCandidate.cartesianVelocity ∧
      (∀ x : ℝ^3, x ≠ 0 → ContDiffAt ℝ 1 frozenCandidate.cartesianVelocity x) ∧
      (∀ x : ℝ^3, x ≠ 0 → PDE.divergence frozenCandidate.cartesianVelocity x = 0) ∧
      ∀ i j, LocallyIntegrable
        (PDE.partialDeriv j (fun x ↦ frozenCandidate.cartesianVelocity x i)) volume :=
  ⟨frozenCandidate.locallyLipschitz_cartesianVelocity.continuous,
    fun x hx ↦ (frozenCandidate.contDiffAt_cartesianVelocity hx).of_le (by simp),
    fun x hx ↦ frozenCandidate.divergence_cartesianVelocity hx,
    fun i j ↦ (frozenCandidate.memLp_partialDeriv_cartesianVelocity_component
      frozenCandidate_scale_pos (p := 2) (by norm_num) i j).locallyIntegrable (by norm_num)⟩

/-- A smooth solenoidal field satisfies the hypotheses of the classical identities. -/
theorem testField_classical {φ : ℝ^3 → ℝ^3} (hφ : IsSolenoidalTestField φ) :
    Continuous φ ∧ (∀ x : ℝ^3, x ≠ 0 → ContDiffAt ℝ 1 φ x) ∧
      (∀ x : ℝ^3, x ≠ 0 → PDE.divergence φ x = 0) ∧
      ∀ i j, LocallyIntegrable (PDE.partialDeriv j (fun x ↦ φ x i)) volume :=
  ⟨hφ.1.continuous, fun _ _ ↦ (hφ.1.of_le (by simp)).contDiffAt, fun x _ ↦ hφ.2.2 x,
    fun i j ↦ (((EuclideanSpace.proj i : ℝ^3 →L[ℝ] ℝ).contDiff.comp hφ.1).partialDeriv j
      (k := 0) (hkr := by simp)).continuous.locallyIntegrable⟩

variable (T : DilationTestSpace 3)

/-- **The tested linearization is the ball form.** For a solenoidal test field supported in
`B(0, ρ)`, `⟨L_Ū φ, φ⟩` with the `L∞` coefficients of the frozen candidate is the principal
similarity form of the ball with the frozen `W^{1,∞}` coefficient and zero compensation. -/
theorem linearization_point_eq_similarityPrincipalForm
    (hT : ∀ φ ∈ T.carrier, IsSolenoidalTestField φ) (φ : T.carrier) {ρ : ℝ}
    (hsupp : tsupport (φ : ℝ^3 → ℝ^3) ⊆ ball 0 ρ) :
    T.linearization frozenLinfty (T.graphPoint φ) (T.point φ) =
      similarityPrincipalForm isOpen_ball isBounded_ball
        (frozenVelocityCoefficient isOpen_ball isBounded_ball) 0
        (ballTestField (hT φ φ.2) hsupp) (ballTestField (hT φ φ.2) hsupp) := by
  have hφ := hT φ φ.2
  obtain ⟨hBc, hB, hBdiv, hBD⟩ := frozenCandidate_classical
  obtain ⟨hVc, hV, hVdiv, hVD⟩ := testField_classical hφ
  have hL := (T.integral_weakEigenDensity_point _ frozenLinfty frozenLinfty_ae 0
    (T.graphPoint φ) φ).2
  rw [zero_smul, add_zero, DilationTestSpace.coe_graphPoint, DilationTestSpace.coe_point] at hL
  rw [← hL]
  have hstar := (integral_weakEigenDensity_eq_integral_inner_profileAdjoint hBc hB hBdiv hBD
    hVc hV hVdiv hVD (representative_testFieldH1_ae hφ.1 hφ.2.1)
    (gradientRepresentative_testFieldH1_ae hφ.1 hφ.2.1) hφ.1 hφ.2.1).2
  rw [DilationTestSpace.toH1]
  rw [hstar, similarityPrincipalForm_ballTestField _ (frozenVelocityCoefficient_base_ae _ _)
    (sum_frozenVelocityCoefficient_deriv _ _) (divergence_ballTestField hφ hsupp) hφ hsupp,
    zeroExtendBall_ballTestField hφ hsupp]
  refine integral_congr_ae ?_
  filter_upwards [representative_testFieldH1_ae hφ.1 hφ.2.1] with x hx
  rw [hx]

/-! ### The capture estimate -/

/-- The weight `c = 493/1000` of the odd energy norm is positive. -/
theorem energyWeight_pos : (0 : ℝ) < Frozen.energyWeight := by
  norm_num [Frozen.energyWeight]

/-- The odd capture constant `1 - θ` is positive. -/
theorem oddCapture_pos : (0 : ℝ) < Frozen.oddCapture := by
  have h := m1Odd_mem
  rw [h.2.2.2]
  have h1 : ((Frozen.m1Odd : ℚ) : ℝ) < 1 := by exact_mod_cast h.2.1
  push_cast
  linarith

/-- On a test field supported in `B(0, ρ)`, `ρ ≥ 32`, the captured pairings of the ball are those
of `B(0, 32)`. -/
theorem setIntegral_inner_ballTestField {φ : ℝ^3 → ℝ^3} {ρ : ℝ} (hρ : 32 ≤ ρ)
    (hφ : IsSolenoidalTestField φ) (hsupp : tsupport φ ⊆ ball 0 ρ) (j : Fin 25) :
    ∫ x in ball (0 : ℝ^3) ρ, ⟪publishedCompensation.cartesianOperator x
        (oddApproximateEigenfunction j x),
        ZeroBoundaryVectorSpace.toLp (ballTestField hφ hsupp) x⟫ =
      ∫ x in ball (0 : ℝ^3) 32,
          ⟪Determinant.compensatedOddEigenfunction publishedCompensation j x, φ x⟫ := by
  have h := ballField_ballTest hφ hsupp
  have hcongr : ∫ x in ball (0 : ℝ^3) ρ, ⟪publishedCompensation.cartesianOperator x
        (oddApproximateEigenfunction j x),
        ZeroBoundaryVectorSpace.toLp (ballTestField hφ hsupp) x⟫ =
      ∫ x in ball (0 : ℝ^3) ρ,
          ⟪Determinant.compensatedOddEigenfunction publishedCompensation j x, φ x⟫ := by
    refine setIntegral_congr_ae measurableSet_ball ?_
    filter_upwards [h] with x hx hxB
    rw [ballField, Set.indicator_of_mem hxB] at hx
    rw [Determinant.compensatedOddEigenfunction, ← hx]
    rfl
  rw [hcongr]
  refine Ball.setIntegral_ball_eq_of_compensation hρ _ fun x hx ↦ ?_
  rw [Determinant.compensatedOddEigenfunction, hx, zero_apply, inner_zero_left]

/-- **The odd capture estimate on test fields.** For an odd solenoidal test field `φ`, in the
energy norm `‖∇φ‖² + c ‖φ‖²`, `(1 - θ) ‖φ‖² ≤ ⟨L_Ū φ, φ⟩ + ‖ℓ φ‖²`. -/
theorem capture_weightedPoint (cert : OddCaptureCertificate)
    (hcomp : ∀ x : ℝ^3, x ≠ 0 → ∀ v : ℝ^3, -(199 / 1000 : ℝ) * ‖v‖ ^ 2 ≤
      ⟪fderiv ℝ frozenCandidate.cartesianVelocity x v +
        publishedCompensation.cartesianOperator x v, v⟫)
    (hT : ∀ φ ∈ T.carrier, IsSolenoidalTestField φ ∧ IsOddAxisymmetric φ) (φ : T.carrier) :
    (Frozen.oddCapture : ℝ) * ‖T.weightedPoint energyWeight_pos φ‖ ^ 2 ≤
      T.weightedLinearization energyWeight_pos frozenLinfty
          (T.weightedGraphPoint energyWeight_pos φ) (T.weightedPoint energyWeight_pos φ) +
        ‖oddCoordinates T energyWeight_pos (T.weightedPoint energyWeight_pos φ)‖ ^ 2 := by
  obtain ⟨hφ, hodd⟩ := hT φ φ.2
  obtain ⟨R, hR⟩ := hφ.2.1.isCompact.isBounded.subset_ball (0 : ℝ^3)
  have hsupp : tsupport (φ : ℝ^3 → ℝ^3) ⊆ ball 0 (max R 32) :=
    hR.trans (ball_subset_ball (le_max_left _ _))
  have hρ : (32 : ℝ) ≤ max R 32 := le_max_right _ _
  have hu := ballTest_mem_oddSector hφ hsupp hodd
  have hcap := odd_E_capture_of_certificates cert (max R 32) hρ
    (frozenVelocityCoefficient isOpen_ball isBounded_ball)
    (sum_frozenVelocityCoefficient_deriv _ _)
    (ae_frozenVelocityCoefficient_compensation _ _ hcomp) ⟨ballTest hφ hsupp, hu⟩
  have e : ((⟨ballTest hφ hsupp, hu⟩ : oddSector (max R 32)) :
      H¹₀(ball (0 : ℝ^3) (max R 32); ℝ^3)) = ballTestField hφ hsupp := rfl
  rw [e] at hcap
  have hgrad : ‖ZeroBoundaryVectorSpace.gradient (ballTestField hφ hsupp)‖ =
      ‖gradientCLM (T.toH1 φ)‖ := by
    rw [← norm_gradientCLM_zeroExtendBall, zeroExtendBall_ballTestField hφ hsupp]
    rfl
  have hmass : ‖ZeroBoundaryVectorSpace.toLp (ballTestField hφ hsupp)‖ =
      ‖massCLM (T.toH1 φ)‖ := by
    rw [← norm_massCLM_zeroExtendBall, zeroExtendBall_ballTestField hφ hsupp]
    rfl
  have hform := linearization_point_eq_similarityPrincipalForm T (fun ψ hψ ↦ (hT ψ hψ).1) φ hsupp
  rw [hgrad, hmass, ← hform] at hcap
  simp only [setIntegral_inner_ballTestField hρ hφ hsupp] at hcap
  have hcap' : (Frozen.oddCapture : ℝ) * (‖gradientCLM (T.toH1 φ)‖ ^ 2 +
      Frozen.energyWeight * ‖massCLM (T.toH1 φ)‖ ^ 2) ≤
      T.linearization frozenLinfty (T.graphPoint φ) (T.point φ) +
        ∑ j : Fin 25, (∫ x in ball (0 : ℝ^3) 32,
          ⟪Determinant.compensatedOddEigenfunction publishedCompensation j x,
              (φ : ℝ^3 → ℝ^3) x⟫) ^ 2 /
            oddCaptureEigenvalue j := hcap
  have hL : T.weightedLinearization energyWeight_pos frozenLinfty
      (T.weightedGraphPoint energyWeight_pos φ) (T.weightedPoint energyWeight_pos φ) =
        T.linearization frozenLinfty (T.graphPoint φ) (T.point φ) := by
    simp only [DilationTestSpace.weightedLinearization_apply,
      DilationTestSpace.weightedGraphPoint, DilationTestSpace.weightedPoint,
      LinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
  have hN : ‖T.weightedPoint energyWeight_pos φ‖ ^ 2 =
      ‖gradientCLM (T.toH1 φ)‖ ^ 2 + Frozen.energyWeight * ‖massCLM (T.toH1 φ)‖ ^ 2 :=
    T.norm_weightedEquiv_sq energyWeight_pos (T.point φ)
  rw [hL, hN]
  linarith [hcap', sum_sq_div_le_norm_oddCoordinates_weightedPoint_sq T energyWeight_pos φ]

/-- The odd capture estimate on the whole weighted graph domain: the capture hypothesis
`(1 - θ) ‖h‖² ≤ ⟨L_Ū h, h⟩ + ‖ℓ h‖²` of the determinant criterion. -/
theorem capture_weightedGraphDomain (cert : OddCaptureCertificate)
    (hcomp : ∀ x : ℝ^3, x ≠ 0 → ∀ v : ℝ^3, -(199 / 1000 : ℝ) * ‖v‖ ^ 2 ≤
      ⟪fderiv ℝ frozenCandidate.cartesianVelocity x v +
        publishedCompensation.cartesianOperator x v, v⟫)
    (hT : ∀ φ ∈ T.carrier, IsSolenoidalTestField φ ∧ IsOddAxisymmetric φ)
    (k : T.weightedGraphDomain energyWeight_pos) :
    (Frozen.oddCapture : ℝ) * ‖(k : T.weighted Frozen.energyWeight)‖ ^ 2 ≤
      T.weightedLinearization energyWeight_pos frozenLinfty k k +
        ‖oddCoordinates T energyWeight_pos k‖ ^ 2 := by
  have h := T.le_weightedLinearization_apply_self energyWeight_pos frozenLinfty
    ((coordTranspose (oddCoordinates T energyWeight_pos)).comp
      (oddCoordinates T energyWeight_pos)) (μ := 0)
    (N := fun w ↦ (Frozen.oddCapture : ℝ) * ‖w‖ ^ 2)
    (continuous_const.mul (continuous_norm.pow 2)) (fun φ ↦ by
      simp only [add_apply, ContinuousLinearMap.comp_apply, zero_smul,
        add_zero, coordTranspose_apply_self]
      exact capture_weightedPoint T cert hcomp hT φ) k
  simpa only [add_apply, ContinuousLinearMap.comp_apply, zero_smul,
    add_zero, coordTranspose_apply_self] using h

/-- **Solvability at the frozen candidate.** For every `μ ≥ 0` and every `f` in the dual of the
weighted energy space there is `h` in the weighted graph domain with
`L_Ū h + ℓ†ℓ h + μ J h = f`. -/
theorem exists_weightedLinearization_add_eq (cert : OddCaptureCertificate)
    (hcomp : ∀ x : ℝ^3, x ≠ 0 → ∀ v : ℝ^3, -(199 / 1000 : ℝ) * ‖v‖ ^ 2 ≤
      ⟪fderiv ℝ frozenCandidate.cartesianVelocity x v +
        publishedCompensation.cartesianOperator x v, v⟫)
    (hT : ∀ φ ∈ T.carrier, IsSolenoidalTestField φ ∧ IsOddAxisymmetric φ) (μ : ℝ) (hμ : 0 ≤ μ)
    (f : StrongDual ℝ (T.weighted Frozen.energyWeight)) :
    ∃ k : T.weightedGraphDomain energyWeight_pos,
      T.weightedLinearization energyWeight_pos frozenLinfty k +
          coordTranspose (oddCoordinates T energyWeight_pos)
            (oddCoordinates T energyWeight_pos k) +
        μ • T.weightedL2Form energyWeight_pos k = f := by
  obtain ⟨k, ⟨hk, -⟩, -⟩ := existsUnique_weighted_graph_solution T energyWeight_pos frozenLinfty
    ((coordTranspose (oddCoordinates T energyWeight_pos)).comp
      (oddCoordinates T energyWeight_pos)) oddCapture_pos μ (fun φ ↦ by
      simp only [add_apply, ContinuousLinearMap.comp_apply,
        smul_apply, coordTranspose_apply_self, smul_eq_mul]
      have h1 := capture_weightedPoint T cert hcomp hT φ
      have h2 := mul_nonneg hμ (T.weightedL2Form_apply_self_nonneg energyWeight_pos
        (T.weightedPoint energyWeight_pos φ))
      linarith) f
  exact ⟨k, hk⟩

end NavierStokes.Nonuniqueness.Eigenvalue
