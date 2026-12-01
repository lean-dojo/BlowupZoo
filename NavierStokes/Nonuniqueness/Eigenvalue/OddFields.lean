/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Capture
public import PDE.Fluid.NavierStokes.Nonuniqueness.Symmetry.OddTests
public import PDE.Fluid.NavierStokes.Selfsimilar.GraphStrongForm

/-!
# The odd finite-rank fields of the determinant route

The determinant route runs on the closed span of the odd axisymmetric solenoidal test fields
`oddTests`, which is the divergence-free part of the odd sector, with the energy norm
`‖∇h‖² + c ‖h‖²`, `c = 493/1000`. A family `B` of odd finite-rank fields with the scale of the
frozen candidate lies in it (`velocityH1_mem_oddTests`), and the determinant fields are
`φ⁰ⱼ = σⱼ Fⱼ` for any weights `σ` (`determinantField`, `Determinant.oddField`), for
Hou, Wang and Yang `σⱼ = λ̄ⱼ^(-1/2)` for the Lean fields. Their strong residuals at the frozen
candidate are `σⱼ (L_Ū Fⱼ + p ∇Pⱼ)` with the stored pressures `Pⱼ` and any multiplier `p`
(`determinantResidual`, `Determinant.strongResidual`).

Each determinant field lies in the weighted graph domain of the linearization at the frozen
candidate, and the weak linearization at it is the `L²` pairing with its strong residual
(`weightedLinearization_determinantField`): the weak eigenvalue density integrates to the
pairing with `L_Ū Fⱼ`, and the pressure gradient pairs to zero with solenoidal tests. This is
the weak-strong hypothesis of the `residual` field of `EigenvalueCertificates`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set SobolevSpace SobolevSpace.GraphSpace
open PDE.Analysis.Operator
open NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.Ball
  NavierStokes.Nonuniqueness.FiniteRank
open scoped ENNReal Sobolev RealInnerProductSpace ContDiff

namespace NavierStokes.Nonuniqueness.Eigenvalue

open NavierStokes.Selfsimilar NavierStokes.Stationary NavierStokes.Nonuniqueness
  NavierStokes.Symmetry

set_option linter.missingDocs true

/-- The odd axisymmetric smooth compactly supported solenoidal test fields. -/
abbrev oddTests : DilationTestSpace 3 :=
  oddSolenoidalTestSpace

/-- The test fields of `oddTests` are odd solenoidal test fields. -/
theorem oddTests_mem {φ : ℝ^3 → ℝ^3} (hφ : φ ∈ oddTests.carrier) :
    IsSolenoidalTestField φ ∧ IsOddAxisymmetric φ :=
  mem_oddSolenoidalTestSpace_iff.mp hφ

/-- An odd finite-rank field lies in the closed span of the odd test fields. -/
theorem velocityH1_mem_oddTests {M L : ℕ} (F : OddCoefficients M L) (hF : 0 < F.scale) :
    F.velocityH1 hF ∈ oddTests.space :=
  (mem_space_oddSolenoidalTestSpace_iff _).mpr
    ⟨F.divergenceCLM_velocityH1 hF, F.velocityH1_mem_oddSectorH1 hF⟩

variable {M L : ℕ} (B : Fin 25 → OddCoefficients M L)
  (hB : ∀ j, (B j).scale = frozenCandidate.scale) (σ : Fin 25 → ℝ)

include hB in
/-- Fields with the scale of the frozen candidate have positive scale. -/
theorem scale_pos_of_eq (j : Fin 25) : 0 < (B j).scale := by
  rw [hB j]
  exact frozenCandidate_scale_pos

/-- The determinant fields `φ⁰ⱼ = σⱼ Fⱼ` in the odd energy space. -/
def determinantField (j : Fin 25) : oddTests.weighted Frozen.energyWeight :=
  Determinant.oddField oddTests energyWeight_pos B (scale_pos_of_eq B hB)
    (fun j ↦ velocityH1_mem_oddTests (B j) (scale_pos_of_eq B hB j)) σ j

/-- The strong residuals `σⱼ (L_Ū Fⱼ + p ∇Pⱼ)` of the determinant fields at the frozen
candidate, with pressure multiplier `p`. -/
def determinantResidual (p : ℝ) (j : Fin 25) : ℝ^3 → ℝ^3 :=
  Determinant.strongResidual B σ frozenCandidate 0 p j

include hB in
/-- The strong residuals are square integrable. -/
theorem memLp_determinantResidual (p : ℝ) (j : Fin 25) :
    MemLp (determinantResidual B σ p j) 2 volume :=
  Determinant.memLp_strongResidual B (scale_pos_of_eq B hB) σ frozenCandidate
    frozenCandidate_scale_pos 0 p j

/-- The weak eigenvalue density of an odd finite-rank field at the frozen candidate integrates
against a solenoidal test field to the pairing with its velocity-pressure residual. -/
theorem integral_weakEigenDensity_velocityH1 (F : OddCoefficients M L) (hF : 0 < F.scale)
    (p : ℝ) {φ : ℝ^3 → ℝ^3} (hφ : IsSolenoidalTestField φ) :
    ∫ x, weakEigenDensity frozenCandidate.cartesianVelocity 0 (F.velocityH1 hF) φ x =
      ∫ x, ⟪F.linearizedPressureResidual frozenCandidate 0 p x, φ x⟫ := by
  obtain ⟨hBc, hBs, hBdiv, hBD⟩ := frozenCandidate_classical
  have hVs : ∀ x : ℝ^3, x ≠ 0 → ContDiffAt ℝ 2 F.cartesianVelocity x := fun x hx ↦
    (F.contDiffAt_cartesianVelocity hx).of_le (by simp)
  have hVD (i j : Fin 3) := (F.memLp_partialDeriv_cartesianVelocity_component hF (p := 2)
    (by norm_num) i j).locallyIntegrable (by norm_num)
  have hVH (i j : Fin 3) := (F.memLp_two_secondPartialDeriv_cartesianVelocity_component hF
    i j j).locallyIntegrable (by norm_num)
  have hlin := integral_weakEigenDensity_eq_integral_inner_stationaryVelocityLinearization
    hBc hBs hBdiv hBD F.continuous_cartesianVelocity hVs
    (fun x hx ↦ F.divergence_cartesianVelocity hx) hVD hVH
    (F.representative_velocityH1 hF) (fun i j ↦ F.gradientCLM_velocityH1_ae hF i j) hφ.1 hφ.2.1
  have hint := integrable_inner_stationaryVelocityLinearization hBc hBs hBdiv hBD
    F.continuous_cartesianVelocity hVs (fun x hx ↦ F.divergence_cartesianVelocity hx) hVD hVH
    hφ.1 hφ.2.1
  have hP2 : MemLp (gradient F.cartesianPressure) 2 volume := by
    simpa only [domainMeasure, Measure.restrict_univ] using
      F.memLp_two_gradient_cartesianPressure hF
  have hPint : Integrable (fun x ↦ ⟪gradient F.cartesianPressure x, φ x⟫) :=
    integrable_inner_of_memLp_two hP2 (hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1)
  have hP0 := integral_inner_gradient_eq_zero
    ((F.memLp_two_cartesianPressure hF).locallyIntegrable (by norm_num))
    (F.hasWeakDerivativeOn_cartesianPressure hF)
    (fun i ↦ (F.memLp_two_partialDeriv_cartesianPressure hF i).locallyIntegrable (by norm_num))
    hφ
  have hpt : (fun x ↦ ⟪F.linearizedPressureResidual frozenCandidate 0 p x, φ x⟫) =
      fun x ↦ ⟪stationaryVelocityLinearization frozenCandidate.cartesianVelocity
          F.cartesianVelocity x, φ x⟫ + p * ⟪gradient F.cartesianPressure x, φ x⟫ := by
    funext x
    simp only [OddCoefficients.linearizedPressureResidual,
      OddCoefficients.linearizedVelocityResidual, linearizedVelocityResidual, zero_smul,
      sub_zero, inner_add_left, real_inner_smul_left]
  rw [hlin, hpt, integral_add hint (hPint.const_mul p), integral_const_mul, hP0, mul_zero,
    add_zero]

/-- The weak eigenvalue density of `σⱼ Fⱼ` integrates against the odd test fields to the
pairing with the strong residual. -/
theorem integral_weakEigenDensity_determinant (p : ℝ) (j : Fin 25) (φ : oddTests.carrier) :
    ∫ x, weakEigenDensity frozenCandidate.cartesianVelocity 0
        (σ j • (B j).velocityH1 (scale_pos_of_eq B hB j)) φ x =
      ∫ x, ⟪determinantResidual B σ p j x, (φ : ℝ^3 → ℝ^3) x⟫ := by
  have hφ := (oddTests_mem φ.2).1
  set F := (B j).velocityH1 (scale_pos_of_eq B hB j)
  have h1 := (integral_weakEigenDensity frozenCandidate.cartesianVelocity frozenLinfty
    frozenLinfty_ae 0 (σ j • F) hφ.1 hφ.2.1).2
  have h2 := (integral_weakEigenDensity frozenCandidate.cartesianVelocity frozenLinfty
    frozenLinfty_ae 0 F hφ.1 hφ.2.1).2
  have h3 := integral_weakEigenDensity_velocityH1 (B j) (scale_pos_of_eq B hB j) p hφ
  have hscal : ∫ x, weakEigenDensity frozenCandidate.cartesianVelocity 0
      (σ j • F) φ x =
      σ j * ∫ x, weakEigenDensity frozenCandidate.cartesianVelocity 0 F φ x := by
    rw [h1, h2]
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  rw [hscal, h3, determinantResidual, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Determinant.strongResidual, real_inner_smul_left]

/-- The determinant field before the weighted identification, as a point of the closed span. -/
def determinantPoint (j : Fin 25) : oddTests.space :=
  ⟨σ j • (B j).velocityH1 (scale_pos_of_eq B hB j),
    oddTests.space.smul_mem _ (velocityH1_mem_oddTests (B j) (scale_pos_of_eq B hB j))⟩

/-- The determinant field is the weighted image of the determinant point. -/
theorem determinantField_eq (j : Fin 25) :
    determinantField B hB σ j =
      oddTests.weightedEquiv energyWeight_pos (determinantPoint B hB σ j) :=
  rfl

/-- **Weak-strong identity for the determinant fields.** The determinant field `φ⁰ⱼ` lies in the
weighted graph domain of the linearization at the frozen candidate, and for every pressure
multiplier `p` the weak linearization applied to it is the `L²` pairing with its strong
residual. -/
theorem exists_determinantField_mem (p : ℝ) (j : Fin 25) :
    ∃ h : determinantField B hB σ j ∈ oddTests.weightedGraphDomain energyWeight_pos,
      ∀ x : oddTests.weighted Frozen.energyWeight,
        oddTests.weightedLinearization energyWeight_pos frozenLinfty
            ⟨determinantField B hB σ j, h⟩ x =
          ⟪massField (determinantResidual B σ p j) (memLp_determinantResidual B hB σ p j),
            oddTests.weightedMass energyWeight_pos x⟫ := by
  rw [determinantField_eq]
  exact oddTests.exists_mem_weightedGraphDomain_weightedLinearization_eq
    frozenCandidate.cartesianVelocity frozenLinfty energyWeight_pos frozenLinfty_ae
    (v := determinantPoint B hB σ j) (memLp_determinantResidual B hB σ p j)
    (integral_weakEigenDensity_determinant B hB σ p j)

/-- The determinant fields lie in the weighted graph domain. -/
theorem determinantField_mem (j : Fin 25) :
    determinantField B hB σ j ∈ oddTests.weightedGraphDomain energyWeight_pos :=
  (exists_determinantField_mem B hB σ 0 j).1

/-- **Weak-strong identity for the determinant fields.** The weak linearization at the frozen
candidate applied to `φ⁰ⱼ` is the `L²` pairing with its strong residual, for every pressure
multiplier `p`. -/
theorem weightedLinearization_determinantField (p : ℝ) (j : Fin 25)
    (x : oddTests.weighted Frozen.energyWeight) :
    oddTests.weightedLinearization energyWeight_pos frozenLinfty
        ⟨determinantField B hB σ j, determinantField_mem B hB σ j⟩ x =
      ⟪massField (determinantResidual B σ p j) (memLp_determinantResidual B hB σ p j),
        oddTests.weightedMass energyWeight_pos x⟫ :=
  (exists_determinantField_mem B hB σ p j).2 x

end NavierStokes.Nonuniqueness.Eigenvalue
