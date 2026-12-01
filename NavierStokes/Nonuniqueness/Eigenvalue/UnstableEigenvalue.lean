/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Certificates
import NavierStokes.Nonuniqueness.Profile.CandidateSymmetry

/-!
# The unstable eigenvalue of the exact profile

**Theorem (the unstable eigenvalue of Hou, Wang and Yang, Proposition 2, by a determinant
criterion).** Given the certificates `EigenvalueCertificates B σ` for a family `B` of 25 odd
finite-rank fields and weights `σ`, the linearization at the exact profile `Ũ = Ū + U₁ + U₂` has an
unstable eigenvalue: there are `μ > 0` and a nonzero divergence-free odd axisymmetric `v ∈ H¹(ℝ³)³`
with `WeakEigenEquation exactProfile μ v` (`exists_unstable_eigen_of_certificates`).

The proof is the finite-rank determinant criterion
`PDE.Analysis.Operator.exists_pos_kernel_of_det_neg` on the odd energy space `E`, the closed span
of the odd solenoidal test fields with the norm `‖∇h‖² + c ‖h‖²`, `c = 493/1000`:

* `D` is the weighted graph domain and `L = L_Ū` the weak linearization at the frozen candidate;
* `L⋆ = L + C` with the perturbation form `C` of the exact correction, `‖C‖ ≤ ε = 93/2500000`;
* `J` is the `L²` form, `ℓ` the coordinates against `μⱼ^(-1/2) Q ψ̄ⱼ`, with `μⱼ` the eigenvalues
  of the capture estimate, and `Φ` the reconstruction from the fields `σⱼ Fⱼ`;
* the capture estimate with `1 - θ = 1 - M₁` and the solvability of
  `L h + ℓ†ℓ h + μ J h = f` come from the odd ball capture estimate;
* `δ ≤ 1/100`, `t_G ≤ 1200` and `det (1 + Λ) < 0` are the determinant certificates, and
  `1 - θ - δ - ε t_G > 0` is checked on the frozen rationals.

A kernel vector `h` of `L⋆ + μ J` satisfies the weak eigenvalue equation at `Ũ` against the odd
solenoidal tests, since the weak eigenvalue density of `Ū + U₁ + U₂` integrates to that of `Ū`
plus the perturbation form. As `h` is odd and `Ũ` even, the equation extends to all
solenoidal tests by averaging over the symmetry group
(`WeakEigenEquation.of_symmetric_tests`).

## Implementation notes

Section 4.4 proves Proposition 2 by a fixed point for the correction `(v, λ)` of the approximate
eigenpair `(v̄, λ̄)`, from the bound (4.55). We use the finite-rank determinant criterion instead,
which needs the odd capture bound from the proof of Lemma 3 and the 25 fields `σⱼ Fⱼ` but not
`(v̄, λ̄)`. So we do not get the orthogonality `⟨v, v̄⟩ = 0` or the bound on `‖v‖ + |λ|` of
Proposition 2.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3).
  Proposition 2: an eigenpair of the second and fourth equations of (1.12) with `λ̃ < 0`.
-/

@[expose] public noncomputable section

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open PDE.Analysis.Operator
open NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.Ball
  NavierStokes.Nonuniqueness.FiniteRank
open scoped Sobolev RealInnerProductSpace ENNReal

namespace NavierStokes.Nonuniqueness

open NavierStokes.Selfsimilar NavierStokes.Stationary NavierStokes.Nonuniqueness
  NavierStokes.Symmetry Eigenvalue

set_option linter.missingDocs true

/-- The finite-rank determinant criterion with the kernel identity read pointwise:
`L h x + C h x + μ J h x = 0` for every `x`, where `L⋆ = L + C`. -/
private theorem exists_pos_apply_eq_zero_of_det_neg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} (D : Submodule ℝ E) (L : D →ₗ[ℝ] StrongDual ℝ E)
    (J : E →L[ℝ] StrongDual ℝ E) (ℓ : E →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Φ : EuclideanSpace ℝ (Fin m) →L[ℝ] E) (hΦ : ∀ q, Φ q ∈ D) {θ δ ε tG cF : ℝ}
    (hcapture : ∀ h : D, (1 - θ) * ‖(h : E)‖ ^ 2 ≤ L h h + ‖ℓ h‖ ^ 2)
    (hres : ∀ h x, |L ⟨Φ (ℓ h), hΦ (ℓ h)⟩ x - coordTranspose ℓ (ℓ h) x| ≤ δ * ‖h‖ * ‖x‖)
    (hδ : 0 ≤ δ) (htG : ∀ h, ‖h + Φ (ℓ h)‖ ≤ tG * ‖h‖)
    (C : E →L[ℝ] StrongDual ℝ E) (hCnorm : ∀ x y, |C x y| ≤ ε * ‖x‖ * ‖y‖) (hε : 0 ≤ ε)
    (hJ : ∀ h, 0 ≤ J h h) (hJℓ : ∀ h, ‖ℓ h‖ ^ 2 ≤ cF * J h h)
    (hsolveL : ∀ μ : ℝ, 0 ≤ μ → ∀ f, ∃ h : D, L h + coordTranspose ℓ (ℓ h) + μ • J h = f)
    (hκ : 0 < 1 - θ - ε) (hβ : 0 < 1 - θ - δ - ε * tG)
    {Λ : Matrix (Fin m) (Fin m) ℝ} (hΛ : ∀ i j, Λ i j = ℓ (Φ (EuclideanSpace.single j 1)) i)
    (hdet : (1 + Λ).det < 0) (Lf : D → E → ℝ) (hLf : ∀ k x, L k x = Lf k x) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ h : D, (h : E) ≠ 0 ∧ ∀ x, Lf h x + C h x + μ * J h x = 0 := by
  have hres' : ∀ h, ‖L ⟨Φ (ℓ h), hΦ (ℓ h)⟩ - coordTranspose ℓ (ℓ h)‖ ≤ δ * ‖h‖ := fun h ↦
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hδ (norm_nonneg h)) fun x ↦ by
      rw [sub_apply, Real.norm_eq_abs]
      exact hres h x
  obtain ⟨μ, hμ, h, hh0, hh⟩ := exists_pos_kernel_of_det_neg D L
    (L + C.toLinearMap ∘ₗ D.subtype) J ℓ Φ hΦ hcapture hres' htG C (fun _ ↦ rfl)
    (ContinuousLinearMap.opNorm_le_bound₂ _ hε fun x y ↦ by
      rw [Real.norm_eq_abs]
      exact hCnorm x y)
    hJ hJℓ hsolveL hκ hβ hΛ hdet
  refine ⟨μ, hμ, h, hh0, fun x ↦ ?_⟩
  have hx := DFunLike.congr_fun hh x
  rw [← hLf]
  simpa using hx

variable (T : DilationTestSpace 3)
  (hT : ∀ φ, φ ∈ T.carrier ↔ IsSolenoidalTestField φ ∧ IsOddAxisymmetric φ)
  (hTsp : ∀ v ∈ T.space, divergenceCLM v = 0 ∧ v ∈ oddSectorH1)
  {b : Fin 3 → DerivLp 3 ∞ Set.univ}
  (hb : ∀ i, (b i : ℝ^3 → ℝ) =ᵐ[volume] fun x ↦ frozenCandidate.cartesianVelocity x i)

include hT hTsp hb in
/-- A kernel vector of the shifted operator at the exact profile solves the weak eigenvalue
equation at the exact profile against every odd solenoidal test field. -/
theorem integral_weakEigenDensity_exactProfile_eq_zero {μ : ℝ}
    {h : T.weightedGraphDomain energyWeight_pos}
    (hh : ∀ x, T.weightedLinearization energyWeight_pos b h x +
      exactPerturbation T (h : T.weighted Frozen.energyWeight) x +
        μ * T.weightedL2Form energyWeight_pos h x = 0)
    {φ : ℝ^3 → ℝ^3} (hφ : IsSolenoidalTestField φ) (hodd : IsOddAxisymmetric φ) :
    ∫ x, weakEigenDensity exactProfile μ (oddInclusion T h) φ x = 0 := by
  set ψ : T.carrier := ⟨φ, (hT φ).mpr ⟨hφ, hodd⟩⟩
  set h' := (T.weightedGraphEquiv energyWeight_pos).symm h
  have hv : ((h' : T.space) : PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))) = oddInclusion T h := by
    rw [oddInclusion_apply, DilationTestSpace.coe_weightedGraphEquiv_symm]
  have hdiv : divergenceCLM (oddInclusion T h) = 0 :=
    (hTsp _ ((T.weightedEquiv energyWeight_pos).symm
      (h : T.weighted Frozen.energyWeight)).2).1
  have hpt := hh (T.weightedPoint energyWeight_pos ψ)
  have e1 : (h' : T.space) = (T.weightedEquiv energyWeight_pos).symm
      (h : T.weighted Frozen.energyWeight) :=
    DilationTestSpace.coe_weightedGraphEquiv_symm _ _ _
  have e2 : (T.weightedEquiv energyWeight_pos).symm
      (T.weightedPoint energyWeight_pos ψ) = T.point ψ :=
    ContinuousLinearEquiv.symm_apply_apply _ _
  have hLin : T.weightedLinearization energyWeight_pos b h
      (T.weightedPoint energyWeight_pos ψ) = T.linearization b h' (T.point ψ) := by
    rw [DilationTestSpace.weightedLinearization_apply, e2]
  have hJ : T.weightedL2Form energyWeight_pos h
      (T.weightedPoint energyWeight_pos ψ) = T.l2Form h' (T.point ψ) := by
    rw [DilationTestSpace.weightedL2Form_apply, DilationTestSpace.l2Form_apply, e1, e2]
  have h2 := (T.integral_weakEigenDensity_point frozenCandidate.cartesianVelocity
    b hb μ h' ψ).2
  rw [add_apply, smul_apply, smul_eq_mul, hv] at h2
  have e3 : oddInclusion T (T.weightedPoint energyWeight_pos ψ) =
      testFieldH1 φ hφ.1 hφ.2.1 := by
    rw [oddInclusion_apply, e2, DilationTestSpace.coe_point]
    rfl
  have hC : exactPerturbation T (h : T.weighted Frozen.energyWeight)
      (T.weightedPoint energyWeight_pos ψ) =
      eigenPerturbation exactCorrection (oddInclusion T h) (testFieldH1 φ hφ.1 hφ.2.1) := by
    rw [exactPerturbation_apply, e3]
  have hint := (integral_weakEigenDensity frozenCandidate.cartesianVelocity b
    hb μ (oddInclusion T h) hφ.1 hφ.2.1).1
  have hadd := (integral_weakEigenDensity_add_representative frozenCandidate.cartesianVelocity
    exactCorrection μ hdiv hφ.1 hφ.2.1 hint).2
  have hEP : ∫ x, weakEigenDensity exactProfile μ (oddInclusion T h) φ x =
      ∫ x, weakEigenDensity (frozenCandidate.cartesianVelocity +
        Stationary.representative exactCorrection) μ (oddInclusion T h) φ x := rfl
  have h2' : ∫ x, weakEigenDensity frozenCandidate.cartesianVelocity μ (oddInclusion T h) φ x =
      T.linearization b h' (T.point ψ) + μ * T.l2Form h' (T.point ψ) := h2
  have hJμ := congrArg (fun t ↦ μ * t) hJ
  linarith [hpt, hLin, hJμ, hC, hadd, h2', hEP]

include hT hTsp hb in
/-- **The determinant route on a space of odd test fields.** Let `T` consist of the odd
solenoidal test fields and have its closed span in the divergence-free part of the odd sector,
and let `b` be the `L∞` class of the frozen candidate. Given the capture estimate with
`1 - θ = 1 - M₁` and the solvability of `L h + ℓ†ℓ h + μ J h = f` for the weak linearization
`L` with coefficient `b`, a split of the exact correction, and fields `φ⁰` of the weighted graph
domain with the amplification bound `t_G = 1200`, the residual bound `δ = 1/100` and
`det (1 + Λ) < 0`, the linearization at the exact profile has an unstable eigenvalue with an odd
divergence-free eigenfunction. -/
theorem exists_unstable_eigen_of_fields
    (L : T.weightedGraphDomain energyWeight_pos →ₗ[ℝ]
      StrongDual ℝ (T.weighted Frozen.energyWeight))
    (hL : ∀ k x, L k x = T.weightedLinearization energyWeight_pos b k x)
    (hcap : ∀ k : T.weightedGraphDomain energyWeight_pos,
      (Frozen.oddCapture : ℝ) * ‖(k : T.weighted Frozen.energyWeight)‖ ^ 2 ≤
        L k k + ‖oddCoordinates T energyWeight_pos k‖ ^ 2)
    (hsolve : ∀ μ : ℝ, 0 ≤ μ → ∀ f : StrongDual ℝ (T.weighted Frozen.energyWeight),
      ∃ k : T.weightedGraphDomain energyWeight_pos,
        L k +
            coordTranspose (oddCoordinates T energyWeight_pos)
              (oddCoordinates T energyWeight_pos k) +
          μ • T.weightedL2Form energyWeight_pos k = f)
    (hsplit : ∃ w₁ w₂, IsExactCorrectionSplit w₁ w₂)
    (φ : Fin 25 → T.weighted Frozen.energyWeight)
    (hφ : ∀ j, φ j ∈ T.weightedGraphDomain energyWeight_pos)
    (htG : ∀ h : T.weighted Frozen.energyWeight,
      ‖h + reconstruction φ (oddCoordinates T energyWeight_pos h)‖ ≤ Frozen.tGMax * ‖h‖)
    (R : Fin 25 → ℝ^3 → ℝ^3) (hR : ∀ j, MemLp (R j) 2 volume)
    (hstrong : ∀ j x, L ⟨φ j, hφ j⟩ x =
      ⟪massField (R j) (hR j), T.weightedMass energyWeight_pos x⟫)
    (hres : ∀ h x : T.weighted Frozen.energyWeight,
      |⟪∑ j, oddCoordinates T energyWeight_pos h j •
          (massField (R j) (hR j) - massField (oddDualField j) (memLp_oddDualField j)),
        T.weightedMass energyWeight_pos x⟫| ≤ Frozen.detResidualMax * ‖h‖ * ‖x‖)
    (hdet : (1 + Determinant.coordinateMatrix T energyWeight_pos oddDualField
      memLp_oddDualField φ).det < 0) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ v : PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3)), v ≠ 0 ∧
      Stationary.divergenceCLM v = 0 ∧
      Nonuniqueness.IsOddAxisymmetric (Stationary.representative v) ∧
      Nonuniqueness.WeakEigenEquation exactProfile μ v := by
  have hε : (0 : ℝ) ≤ Frozen.epsDet := by norm_num [Frozen.epsDet]
  have hκ : 0 < 1 - (1 - (Frozen.oddCapture : ℝ)) - Frozen.epsDet := by
    rw [sub_sub_cancel]
    have := Frozen.determinant_margin_pos (δ := Frozen.detResidualMax) (t := Frozen.tGMax)
      le_rfl le_rfl
    have hd : (0 : ℝ) ≤ Frozen.detResidualMax := by norm_num [Frozen.detResidualMax]
    have ht : (Frozen.epsDet : ℝ) ≤ Frozen.epsDet * Frozen.tGMax := by
      norm_num [Frozen.epsDet, Frozen.tGMax]
    linarith
  have hβ : 0 < 1 - (1 - (Frozen.oddCapture : ℝ)) - Frozen.detResidualMax -
      Frozen.epsDet * Frozen.tGMax := by
    rw [sub_sub_cancel]
    exact Frozen.determinant_margin_pos le_rfl le_rfl
  have hcap' : ∀ k : T.weightedGraphDomain energyWeight_pos,
      (1 - (1 - (Frozen.oddCapture : ℝ))) * ‖(k : T.weighted Frozen.energyWeight)‖ ^ 2 ≤
        L k k + ‖oddCoordinates T energyWeight_pos k‖ ^ 2 := fun k ↦ by
    rw [sub_sub_cancel]
    exact hcap k
  have hres' : ∀ h x : T.weighted Frozen.energyWeight,
      |L ⟨reconstruction φ (oddCoordinates T energyWeight_pos h), reconstruction_mem hφ _⟩ x -
        coordTranspose (oddCoordinates T energyWeight_pos)
          (oddCoordinates T energyWeight_pos h) x| ≤ Frozen.detResidualMax * ‖h‖ * ‖x‖ :=
    fun h x ↦ by
      rw [apply_reconstruction_sub_coordTranspose T energyWeight_pos L φ hφ R hR hstrong]
      exact hres h x
  have hδ : (0 : ℝ) ≤ Frozen.detResidualMax := by norm_num [Frozen.detResidualMax]
  obtain ⟨μ, hμ, h, hh0, hh⟩ := exists_pos_apply_eq_zero_of_det_neg
    (T.weightedGraphDomain energyWeight_pos) L
    (T.weightedL2Form energyWeight_pos) (oddCoordinates T energyWeight_pos)
    (reconstruction φ) (reconstruction_mem hφ) hcap' hres' hδ htG (exactPerturbation T)
    (abs_exactPerturbation_le T hsplit) hε
    (T.weightedL2Form_apply_self_nonneg energyWeight_pos)
    (norm_oddCoordinates_sq_le T energyWeight_pos) hsolve hκ hβ
    (Determinant.coordinateMatrix_eq T energyWeight_pos oddDualField memLp_oddDualField φ) hdet
    (fun k x ↦ T.weightedLinearization energyWeight_pos b k x) hL
  have hmem := hTsp _ ((T.weightedEquiv energyWeight_pos).symm
    (h : T.weighted Frozen.energyWeight)).2
  refine ⟨μ, hμ, oddInclusion T h, ?_, hmem.1, hmem.2, ?_⟩
  · intro hzero
    apply hh0
    have h1 : (T.weightedEquiv energyWeight_pos).symm
        (h : T.weighted Frozen.energyWeight) = 0 := Subtype.ext hzero
    simpa using h1
  · obtain ⟨-, -, -, -, heven⟩ := exactProfile_spec_of_exists hsplit
    refine WeakEigenEquation.of_symmetric_tests heven
      (frozenCandidate.aestronglyMeasurable_add_representative exactCorrection)
      (frozenCandidate.locallyIntegrable_norm_add_representative_sq exactCorrection) hmem.2
      fun ψ hψ hodd ↦ integral_weakEigenDensity_exactProfile_eq_zero T hT hTsp hb ?_ hψ hodd
    exact hh

/-- **The unstable eigenvalue of the exact profile**, conditional on the certificates: there are
`μ > 0` and a nonzero divergence-free odd axisymmetric `v ∈ H¹(ℝ³)³` solving the weak eigenvalue
equation `L_Ũ v = μ v` at the exact profile (`λ̃ = -μ < 0` in Hou–Wang–Yang (1.12)). -/
theorem exists_unstable_eigen_of_certificates {M L : ℕ} (B : Fin 25 → OddCoefficients M L)
    (σ : Fin 25 → ℝ) [hcert : EigenvalueCertificates B σ] :
    ∃ μ : ℝ, 0 < μ ∧ ∃ v : PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3)), v ≠ 0 ∧
      Stationary.divergenceCLM v = 0 ∧
      Nonuniqueness.IsOddAxisymmetric (Stationary.representative v) ∧
      Nonuniqueness.WeakEigenEquation exactProfile μ v := by
  have hB := hcert.scale_eq
  obtain ⟨p, hres⟩ := hcert.residual
  have hTc : ∀ ψ ∈ oddTests.carrier, IsSolenoidalTestField ψ ∧ IsOddAxisymmetric ψ :=
    fun ψ hψ ↦ oddTests_mem hψ
  exact exists_unstable_eigen_of_fields oddTests (fun _ ↦ mem_oddSolenoidalTestSpace_iff)
    (fun v hv ↦ (mem_space_oddSolenoidalTestSpace_iff v).mp hv) frozenLinfty_ae
    (oddTests.weightedLinearization energyWeight_pos frozenLinfty) (fun _ _ ↦ rfl)
    (capture_weightedGraphDomain oddTests hcert.odd_capture hcert.fluid_compensation hTc)
    (fun μ hμ f ↦ exists_weightedLinearization_add_eq oddTests hcert.odd_capture
      hcert.fluid_compensation hTc μ hμ f)
    hcert.exact_split (determinantField B hB σ) (determinantField_mem B hB σ) hcert.amplification
    (determinantResidual B σ p) (memLp_determinantResidual B hB σ p)
    (weightedLinearization_determinantField B hB σ p) hres (not_le.mp hcert.det_neg)

end NavierStokes.Nonuniqueness
