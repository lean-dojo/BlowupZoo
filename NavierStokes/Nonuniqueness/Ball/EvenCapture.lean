/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.EvenCaptureCertificate
public import NavierStokes.Nonuniqueness.Ball.SectorRestriction
public import NavierStokes.Nonuniqueness.Ball.TrialTail
public import NavierStokes.Nonuniqueness.Ball.MassMatrix
import NavierStokes.Nonuniqueness.Ball.RootBasisParameters

/-!
# The even capture estimate on balls

For `ρ ≥ 32` and every field `u` of the even sector `Nonuniqueness.evenSector ρ` of
`H¹₀(B(0, ρ))³`,

```text
∫_{B(0,ρ)} ⟪Q u, u⟫ - ∑ⱼ (∫_{B(0,ρ)} ⟪u, Q ψ̄ⱼ⟫)² / λ̃ⱼ ≤ M₁ ‖∇u‖² + M₂ ‖u‖²
```

with the `19` even approximate eigenfunctions `ψ̄_j`, the capture eigenvalues
`λ̃_j = (1 - κ) λ̄_j` (`κ = 2⁻¹²`), the published compensation `Q` and the frozen constants
`M₁ = K₅ + K₆ / (1 - ε₄²) ≈ 0.8963` and `M₂ = η₂ M₁ + ε₃ p₀ / (1 - ε₃) ≈ 0.00448`
(`even_capture_of_certificates`), given the finite certificates `EvenCaptureCertificate`. This is
the upper bound of `I₁ + I₂` in the proof of HWY Lemma 3, for the even sector, with the sharp
factor `1 / (1 - ε₄²)` of the finite-rank capture lemma.

The left side carries the published compensation, not the shifted `Q_δ`: the frozen `M₂` is the
constant of `finiteRank_capture_le_of_shift_gram`, which captures `Q` itself; with `Q_δ` on the
left the mass constant would be `M₂ + δ_Q`, more than the slack of the frozen coercivity budget.

The proof restricts `u` to `B(0, 32)`, where `Q` lives (`capture_of_sectorSubmodule_capture`),
and applies `sector_capture_of_matrices` to the even trial family `evenBasisField` of the `1257`
even ball modes below the cut `100`: their values are the basis functions at the exact roots
(`NavierStokes.Nonuniqueness.Ball.RootEnclosures`), they are orthogonal in `L²(B(0, 32))`
(`integral_inner_besselBasis_eq_zero`), their energy pairings are those of weak eigenfunctions
(`energyPairing_mode`), and the tail bound is `even_tail_bound`, from the completeness of the
ball modes (`eigen_mem_closure_modes`).

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v2](https://arxiv.org/abs/2509.25116v2).
  The proof of Lemma 3 in Appendix B: the bound of `I₁ + I₂`, in the sector of `U`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open MeasureTheory Metric PDE.Fluid.Stokes.Ball NavierStokes.SpectralProfile SobolevSpace
  SobolevSpace.GraphSpace
open scoped Sobolev RealInnerProductSpace

/-- The value of an even trial field is its basis function. -/
theorem sectorValue_evenBasisField_ae (k : Fin 1257) :
    (sectorValue false (evenBasisField k) : ℝ^3 → ℝ^3)
      =ᵐ[volume.restrict (ball (0 : ℝ^3) 32)] evenTrialFunction k :=
  vectorWkpValueCLM_smoothH1Field 32
    (besselBasis_contDiff 32 (evenMode k).kind (evenMode k).degree (evenRoot k))

/-- The energy pairing with an even trial field: a weak eigenfunction with eigenvalue
`(α_k / 32)²`. -/
theorem sectorEnergyForm_evenBasisField_eq (f : sectorSubmodule 32 false) (k : Fin 1257) :
    sectorEnergyForm 32 Frozen.eta2 false f (evenBasisField k) =
      ((evenRoot k / 32) ^ 2 + Frozen.eta2) *
        ∫ x in ball (0 : ℝ^3) 32, ⟪sectorValue false f x, evenTrialFunction k x⟫ := by
  rw [sectorEnergyForm_evenBasisField, energyPairing_mode (by norm_num) (evenRoot_spec k).2 _
    (mem_sectorSubmodule_iff.mp f.2).1]
  have h : ∫ x in ball (0 : ℝ^3) 32, ⟪sectorValue false f x, evenTrialFunction k x⟫ =
      evenBasisScale k * ∫ x in ball (0 : ℝ^3) 32, ⟪vectorWkpValueCLM (ballFieldsCLM 32 f) x,
        mode 32 (evenMode k).kind (evenMode k).degree (evenRoot k) x⟫ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [evenTrialFunction, evenBasisFunction_evenRoot, Pi.smul_apply, real_inner_smul_right]
    rfl
  rw [h]
  ring

/-- The even basis functions at distinct coordinates are orthogonal on `B(0, 32)`. -/
theorem ballMassMatrix_evenTrialFunction_eq_zero {k l : Fin 1257} (h : k ≠ l) :
    ballMassMatrix evenTrialFunction k l = 0 := by
  rw [ballMassMatrix, Matrix.of_apply]
  exact integral_inner_besselBasis_eq_zero (by norm_num) (basisParameters_evenRoot k)
    (basisParameters_evenRoot l) (evenRoot_spec k).2 (evenRoot_spec l).2 (evenRoot_pos k).le
    (evenRoot_pos l).le fun he ↦ h (evenRoot_injective he)

/-- The even trial fields form a trial family of ball modes. -/
theorem isBallTrialFamily_even : IsBallTrialFamily evenBasisField evenTrialFunction evenRoot where
  value := sectorValue_evenBasisField_ae
  energy := sectorEnergyForm_evenBasisField_eq
  orthogonal _ _ h := ballMassMatrix_evenTrialFunction_eq_zero h
  tail f hf := even_tail_bound (by norm_num [Frozen.eta2]) f hf

/-- The frozen even capture constants in the form of the finite-rank capture lemma. -/
theorem cast_m1Even : (Frozen.m1Even : ℝ) =
    Frozen.k5 + (Frozen.k6Even : ℝ) / (1 - (Frozen.eps4Even : ℝ) ^ 2) := by
  push_cast [Frozen.m1Even]
  ring

/-- The frozen even mass constant in the form of the finite-rank capture lemma. -/
theorem cast_m2Even : (Frozen.m2Even : ℝ) =
    (Frozen.eta2 : ℝ) * (Frozen.k5 + (Frozen.k6Even : ℝ) / (1 - (Frozen.eps4Even : ℝ) ^ 2)) +
      (Frozen.eps3 : ℝ) * Frozen.p0Even / (1 - (Frozen.eps3 : ℝ)) := by
  push_cast [Frozen.m2Even, Frozen.m1Even]
  ring

/-- The even capture constants are nonnegative, and `M₁ < 1`. -/
theorem m1Even_mem : 0 ≤ Frozen.m1Even ∧ Frozen.m1Even < 1 ∧ 0 ≤ Frozen.m2Even := by
  norm_num [Frozen.m1Even, Frozen.m2Even, Frozen.k5, Frozen.lambdaQ, Frozen.deltaQ, Frozen.eta2,
    Frozen.besselCut, Frozen.ballRadius, Frozen.k6Even, Frozen.eps4Even, Frozen.eps3,
    Frozen.p0Even]

/-- **The even capture estimate on `B(0, 32)`** from the finite certificates: on the even sector
subspace of `H¹(B(0, 32))³`,
`∫ ⟪Q f, f⟫ - ∑ⱼ (∫ ⟪f, Q ψ̄ⱼ⟫)² / λ̃ⱼ ≤ M₁ ‖∇f‖² + M₂ ‖f‖²`. -/
theorem even_ball_capture_of_certificates [EvenCaptureCertificate]
    (f : sectorSubmodule 32 false) :
    (∫ x in ball (0 : ℝ^3) 32,
        ⟪publishedCompensation.cartesianOperator x (sectorValue false f x),
          sectorValue false f x⟫) -
      ∑ j : Fin 19, (∫ x in ball (0 : ℝ^3) 32, ⟪sectorValue false f x,
        publishedCompensation.cartesianOperator x (evenApproximateEigenfunction j x)⟫) ^ 2 /
          evenCaptureEigenvalue j ≤
      Frozen.m1Even * ‖sectorGradient false f‖ ^ 2 + Frozen.m2Even * ‖sectorValue false f‖ ^ 2 := by
  have hμmax : ∀ j, evenCaptureEigenvalue j ≤ Frozen.eigenvalueMaxEven := fun j ↦ by
    exact (evenCaptureEigenvalue_le j).trans_eq (by norm_num [Frozen.eigenvalueMaxEven])
  have h := sector_capture_of_matrices isBallTrialFamily_even evenCaptureCoefficients
    evenCaptureEigenvalue evenApproximateEigenfunction evenApproximateEigenfunction_eq_sum
    (K₆ := Frozen.k6Even) (ε₃ := Frozen.eps3) (ε₄ := Frozen.eps4Even) (g := Frozen.gram)
    (μmax := Frozen.eigenvalueMaxEven) (p₀ := Frozen.p0Even)
    evenCaptureEigenvalue_pos hμmax
    (by norm_num [Frozen.eigenvalueMaxEven])
    (by exact_mod_cast Frozen.eigenvalueMaxEven_mul_gram_le)
    (by norm_num [Frozen.k6Even]) (by norm_num [Frozen.eps3]) (by norm_num [Frozen.eps3])
    (by norm_num [Frozen.eps4Even]) (by norm_num [Frozen.gram])
    EvenCaptureCertificate.k6 EvenCaptureCertificate.eps3 EvenCaptureCertificate.eps4
    EvenCaptureCertificate.gram f
  rw [cast_m1Even, cast_m2Even]
  exact h

/-- **The even capture estimate on balls** (the bound of `I₁ + I₂` in the proof of HWY Lemma 3,
even sector), conditional on the finite certificates `EvenCaptureCertificate`. For `ρ ≥ 32` and
`u` in the even sector of `H¹₀(B(0, ρ))³`,
`∫ ⟪Q u, u⟫ - ∑ⱼ (∫ ⟪u, Q ψ̄ⱼ⟫)² / λ̃ⱼ ≤ M₁ ‖∇u‖² + M₂ ‖u‖²` over `B(0, ρ)`, with the published
compensation `Q`, the `19` even approximate eigenpairs and the frozen
`M₁ = K₅ + K₆ / (1 - ε₄²)`, `M₂ = η₂ M₁ + ε₃ p₀ / (1 - ε₃)`. -/
theorem even_capture_of_certificates [EvenCaptureCertificate] (ρ : ℝ) (hρ : 32 ≤ ρ)
    (u : Nonuniqueness.evenSector ρ) :
    (∫ x in ball (0 : ℝ^3) ρ, ⟪publishedCompensation.cartesianOperator x
        (ZeroBoundaryVectorSpace.toLp (u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3)) x),
        ZeroBoundaryVectorSpace.toLp (u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3)) x⟫) -
      ∑ j : Fin 19, (∫ x in ball (0 : ℝ^3) ρ,
        ⟪ZeroBoundaryVectorSpace.toLp (u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3)) x,
          publishedCompensation.cartesianOperator x (evenApproximateEigenfunction j x)⟫) ^ 2 /
          evenCaptureEigenvalue j ≤
      Frozen.m1Even * ‖ZeroBoundaryVectorSpace.gradient (u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 +
        Frozen.m2Even * ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 := by
  obtain ⟨h1, -, h2⟩ := m1Even_mem
  exact capture_of_sectorSubmodule_capture hρ evenApproximateEigenfunction
    evenCaptureEigenvalue (by exact_mod_cast h1) (by exact_mod_cast h2)
    even_ball_capture_of_certificates _ (LinearMap.mem_ker.mp u.1.2)
    (Symmetry.isInSector_false_iff.mpr u.2)

end NavierStokes.Nonuniqueness.Ball
