/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.DeterminantBracket
public import NavierStokes.Nonuniqueness.Eigenvalue.UnstableEigenvalue
public import NavierStokes.Nonuniqueness.Profile.FluidCompensation
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Gram
public import NavierStokes.Nonuniqueness.ProfilePerturbation
import NavierStokes.Nonuniqueness.Profile.CandidateSymmetry

/-!
# Locating the unstable eigenvalue of the exact profile

The determinant route of `exists_unstable_eigen_of_certificates` finds some `μ > 0`. Here the
criterion runs at two shifts `0 ≤ a ≤ b`
(`PDE.Analysis.Operator.exists_kernel_mem_Ioo_of_det_mul_neg`):
for two families of 25 odd finite-rank fields `A` and `B` with weights `σA`, `σB`, the fields
`φ⁰ⱼ = σⱼ Fⱼ` of `A` reconstruct for `L_Ū + a` and those of `B` for `L_Ū + b`. Their strong
residuals are those of the linearized residual with spectral parameter `-a` and `-b`
(`shiftedResidual`): `(L_Ū + a) φ⁰ⱼ` is the `L²` pairing with
`σⱼ (L_Ū Fⱼ + a Fⱼ + p ∇Pⱼ)` (`weightedLinearization_add_determinantField`).

**`exists_unstable_eigen_mem_Ioo_of_fields`.** If both reconstructions satisfy the amplification
and residual bounds with margins `1 - θ - δ - ε' t > 0`, `ε' = 2.315 · 10⁻⁵`
(`abs_exactPerturbation_le_sharp`), and the determinants `det (1 + Λ)` of the two families have
opposite signs, the linearization at the exact profile has an eigenvalue `λ̃ = -μ` with
`a < μ < b` and a nonzero divergence-free odd eigenfunction in `H¹(ℝ³)³`. The capture estimate,
the solvability of the coercive problems, the fluid compensation and the split of the exact
correction are those of the route at `μ = 0`, proved without hypotheses.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3).
  Proposition 2, with the eigenvalue `λ̃` of equation (1.12) located between two shifts.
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

local notation "H" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))

namespace Eigenvalue

/-! ### Mass coordinates -/

/-- The mass coordinates of a sum of square-integrable fields. -/
theorem massField_add {f g : ℝ^3 → ℝ^3} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    massField (f + g) (hf.add hg) = massField f hf + massField g hg := by
  unfold massField
  rw [← WithLp.toLp_add]
  congr 1

/-- The mass coordinates of a multiple of a square-integrable field. -/
theorem massField_smul (c : ℝ) {g : ℝ^3 → ℝ^3} (hg : MemLp g 2 volume) :
    massField (c • g) (hg.const_smul c) = c • massField g hg := by
  unfold massField
  rw [← WithLp.toLp_smul]
  congr 1

/-- The mass coordinates of an `H¹` field are those of any square-integrable field that agrees
with its representative almost everywhere. -/
theorem massCLM_eq_massField {v : H} {g : ℝ^3 → ℝ^3} (hg : MemLp g 2 volume)
    (hv : representative v =ᵐ[volume] g) : massCLM v = massField g hg := by
  refine PiLp.ext fun i ↦ ?_
  refine Lp.ext ?_
  have h1 : (massCLM v i : ℝ^3 → ℝ) =ᵐ[volume] fun x ↦ g x i := by
    filter_upwards [hv] with x hx
    rw [← hx, representative_apply]
  have h2 := massField_apply_ae g hg i
  simp only [domainMeasure, Measure.restrict_univ]
  exact h1.trans h2.symm

/-! ### The shifted strong residuals -/

variable {M L : ℕ} (B : Fin 25 → OddCoefficients M L)
  (hB : ∀ j, (B j).scale = frozenCandidate.scale) (σ : Fin 25 → ℝ)

/-- The strong residuals `σⱼ (L_Ū Fⱼ + a Fⱼ + p ∇Pⱼ)` of the determinant fields at the shift `a`:
the linearized residual with spectral parameter `-a`. -/
def shiftedResidual (a p : ℝ) (j : Fin 25) : ℝ^3 → ℝ^3 :=
  Determinant.strongResidual B σ frozenCandidate (-a) p j

include hB in
/-- The shifted strong residuals are square integrable. -/
theorem memLp_shiftedResidual (a p : ℝ) (j : Fin 25) :
    MemLp (shiftedResidual B σ a p j) 2 volume :=
  Determinant.memLp_strongResidual B (scale_pos_of_eq B hB) σ frozenCandidate
    frozenCandidate_scale_pos (-a) p j

/-- The shifted residual is the residual at the shift `0` plus `a` times the field. -/
theorem shiftedResidual_eq (a p : ℝ) (j : Fin 25) :
    shiftedResidual B σ a p j =
      determinantResidual B σ p j + a • (σ j • (B j).cartesianVelocity) := by
  funext x
  simp only [shiftedResidual, determinantResidual, Determinant.strongResidual,
    OddCoefficients.linearizedPressureResidual, OddCoefficients.linearizedVelocityResidual,
    NavierStokes.SpectralProfile.linearizedVelocityResidual, Pi.add_apply, Pi.smul_apply,
    zero_smul, sub_zero, neg_smul, sub_neg_eq_add, smul_add]
  rw [smul_comm a (σ j)]
  abel

include hB in
/-- The determinant fields are square integrable. -/
theorem memLp_smul_cartesianVelocity (j : Fin 25) :
    MemLp (σ j • (B j).cartesianVelocity) 2 volume := by
  have h := (B j).memLp_two_cartesianVelocity (scale_pos_of_eq B hB j)
  exact h.const_smul (σ j)

include hB in
/-- The `L²` form at a determinant field is the pairing with `σⱼ Fⱼ`. -/
theorem weightedL2Form_determinantField (j : Fin 25)
    (x : oddTests.weighted Frozen.energyWeight) :
    oddTests.weightedL2Form energyWeight_pos (determinantField B hB σ j) x =
      ⟪massField (σ j • (B j).cartesianVelocity) (memLp_smul_cartesianVelocity B hB σ j),
        oddTests.weightedMass energyWeight_pos x⟫ := by
  rw [DilationTestSpace.weightedL2Form_apply, ← massForm_apply, massForm,
    ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply, determinantField_eq,
    ContinuousLinearEquiv.symm_apply_apply, DilationTestSpace.weightedMass_apply]
  congr 1
  have hv := massCLM_eq_massField ((B j).memLp_two_cartesianVelocity (scale_pos_of_eq B hB j))
    ((B j).representative_velocityH1 (scale_pos_of_eq B hB j))
  change massCLM (σ j • (B j).velocityH1 (scale_pos_of_eq B hB j)) = _
  rw [map_smul, hv, ← massField_smul]

include hB in
/-- **Weak-strong identity at a shift.** For every pressure multiplier `p` and shift `a`, the weak
linearization at the frozen candidate plus `a` times the `L²` form, applied to the determinant
field `φ⁰ⱼ`, is the `L²` pairing with the shifted strong residual. -/
theorem weightedLinearization_add_determinantField (a p : ℝ) (j : Fin 25)
    (x : oddTests.weighted Frozen.energyWeight) :
    oddTests.weightedLinearization energyWeight_pos frozenLinfty
        ⟨determinantField B hB σ j, determinantField_mem B hB σ j⟩ x +
      a * oddTests.weightedL2Form energyWeight_pos (determinantField B hB σ j) x =
      ⟪massField (shiftedResidual B σ a p j) (memLp_shiftedResidual B hB σ a p j),
        oddTests.weightedMass energyWeight_pos x⟫ := by
  rw [weightedLinearization_determinantField B hB σ p j, weightedL2Form_determinantField]
  have hm : massField (shiftedResidual B σ a p j) (memLp_shiftedResidual B hB σ a p j) =
      massField (determinantResidual B σ p j) (memLp_determinantResidual B hB σ p j) +
        a • massField (σ j • (B j).cartesianVelocity) (memLp_smul_cartesianVelocity B hB σ j) := by
    rw [← massField_smul, ← massField_add]
    congr 1
    exact shiftedResidual_eq B σ a p j
  rw [hm, inner_add_left, real_inner_smul_left]

/-! ### The eigenvalue in an interval -/

/-- The odd capture constant exceeds the tighter perturbation constant. -/
theorem epsSharp_lt_oddCapture : (epsSharp : ℝ) < Frozen.oddCapture := by
  have h := Frozen.determinant_margin_pos (δ := Frozen.detResidualMax) (t := Frozen.tGMax)
    le_rfl le_rfl
  have h1 : (epsSharp : ℝ) ≤ Frozen.detResidualMax + Frozen.epsDet * Frozen.tGMax := by
    norm_num [epsSharp, Frozen.detResidualMax, Frozen.epsDet, Frozen.tGMax]
  linarith

/-- The residual bound of a reconstruction at a shift, in operator form, from the bound of the
pairing with the `L²` representers of the shifted strong residuals less the dual fields. -/
theorem norm_shifted_reconstruction_sub_le {M L : ℕ} (B : Fin 25 → OddCoefficients M L)
    (hB : ∀ j, (B j).scale = frozenCandidate.scale) (σ : Fin 25 → ℝ) (a p : ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ)
    (hres : ∀ h x : oddTests.weighted Frozen.energyWeight,
      |⟪∑ j, oddCoordinates oddTests energyWeight_pos h j •
          (massField (shiftedResidual B σ a p j) (memLp_shiftedResidual B hB σ a p j) -
            massField (oddDualField j) (memLp_oddDualField j)),
        oddTests.weightedMass energyWeight_pos x⟫| ≤ δ * ‖h‖ * ‖x‖)
    (h : oddTests.weighted Frozen.energyWeight) :
    ‖oddTests.weightedLinearization energyWeight_pos frozenLinfty
          ⟨reconstruction (determinantField B hB σ) (oddCoordinates oddTests energyWeight_pos h),
            reconstruction_mem (determinantField_mem B hB σ) _⟩ +
        a • oddTests.weightedL2Form energyWeight_pos
          (reconstruction (determinantField B hB σ) (oddCoordinates oddTests energyWeight_pos h)) -
        coordTranspose (oddCoordinates oddTests energyWeight_pos)
          (oddCoordinates oddTests energyWeight_pos h)‖ ≤ δ * ‖h‖ := by
  set D := oddTests.weightedGraphDomain energyWeight_pos
  set Lop : D →ₗ[ℝ] StrongDual ℝ (oddTests.weighted Frozen.energyWeight) :=
    oddTests.weightedLinearization energyWeight_pos frozenLinfty +
      (a • oddTests.weightedL2Form energyWeight_pos).toLinearMap ∘ₗ D.subtype with hLop
  have hstrong : ∀ j x, Lop ⟨determinantField B hB σ j, determinantField_mem B hB σ j⟩ x =
      ⟪massField (shiftedResidual B σ a p j) (memLp_shiftedResidual B hB σ a p j),
        oddTests.weightedMass energyWeight_pos x⟫ := fun j x ↦ by
    rw [← weightedLinearization_add_determinantField B hB σ a p j x, hLop]
    simp
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hδ (norm_nonneg h)) fun x ↦ ?_
  have he := apply_reconstruction_sub_coordTranspose oddTests energyWeight_pos Lop
    (determinantField B hB σ) (determinantField_mem B hB σ) (shiftedResidual B σ a p)
    (memLp_shiftedResidual B hB σ a p) hstrong (oddCoordinates oddTests energyWeight_pos h) x
  have hLx : Lop ⟨reconstruction (determinantField B hB σ)
        (oddCoordinates oddTests energyWeight_pos h),
        reconstruction_mem (determinantField_mem B hB σ) _⟩ x =
      (oddTests.weightedLinearization energyWeight_pos frozenLinfty
          ⟨reconstruction (determinantField B hB σ) (oddCoordinates oddTests energyWeight_pos h),
            reconstruction_mem (determinantField_mem B hB σ) _⟩ +
        a • oddTests.weightedL2Form energyWeight_pos
          (reconstruction (determinantField B hB σ)
            (oddCoordinates oddTests energyWeight_pos h))) x := by
    rw [hLop]
    simp
  rw [sub_apply, Real.norm_eq_abs, ← hLx, he]
  exact hres h x

/-- The determinant criterion on an interval with the kernel identity read pointwise:
`L h x + C h x + μ J h x = 0` for every `x`, with the perturbation bound in the form
`|C x y| ≤ ε ‖x‖ ‖y‖`. -/
theorem exists_mem_Ioo_apply_eq_zero_of_det_mul_neg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} (D : Submodule ℝ E) (L : D →ₗ[ℝ] StrongDual ℝ E)
    (J : E →L[ℝ] StrongDual ℝ E) (ℓ : E →L[ℝ] EuclideanSpace ℝ (Fin m)) {θ ε : ℝ}
    (hcapture : ∀ h : D, (1 - θ) * ‖(h : E)‖ ^ 2 ≤ L h h + ‖ℓ h‖ ^ 2)
    (C : E →L[ℝ] StrongDual ℝ E) (hCnorm : ∀ x y, |C x y| ≤ ε * ‖x‖ * ‖y‖) (hε : 0 ≤ ε)
    (hJ : ∀ h, 0 ≤ J h h)
    (hsolveL : ∀ μ : ℝ, 0 ≤ μ → ∀ f, ∃ h : D, L h + coordTranspose ℓ (ℓ h) + μ • J h = f)
    (hκ : 0 < 1 - θ - ε) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (Φa Φb : EuclideanSpace ℝ (Fin m) →L[ℝ] E) (hΦa : ∀ q, Φa q ∈ D) (hΦb : ∀ q, Φb q ∈ D)
    {δa δb ta tb : ℝ}
    (hresa : ∀ h, ‖L ⟨Φa (ℓ h), hΦa (ℓ h)⟩ + a • J (Φa (ℓ h)) - coordTranspose ℓ (ℓ h)‖ ≤
      δa * ‖h‖)
    (hresb : ∀ h, ‖L ⟨Φb (ℓ h), hΦb (ℓ h)⟩ + b • J (Φb (ℓ h)) - coordTranspose ℓ (ℓ h)‖ ≤
      δb * ‖h‖)
    (htGa : ∀ h, ‖h + Φa (ℓ h)‖ ≤ ta * ‖h‖) (htGb : ∀ h, ‖h + Φb (ℓ h)‖ ≤ tb * ‖h‖)
    (hβa : 0 < 1 - θ - δa - ε * ta) (hβb : 0 < 1 - θ - δb - ε * tb)
    {Λa Λb : Matrix (Fin m) (Fin m) ℝ}
    (hΛa : ∀ i j, Λa i j = ℓ (Φa (EuclideanSpace.single j 1)) i)
    (hΛb : ∀ i j, Λb i j = ℓ (Φb (EuclideanSpace.single j 1)) i)
    (hdet : (1 + Λa).det * (1 + Λb).det < 0) (Lf : D → E → ℝ) (hLf : ∀ k x, L k x = Lf k x) :
    ∃ μ ∈ Set.Ioo a b, ∃ h : D, (h : E) ≠ 0 ∧ ∀ x, Lf h x + C h x + μ * J h x = 0 := by
  obtain ⟨μ, hμ, h, hh0, hh⟩ := exists_kernel_mem_Ioo_of_det_mul_neg D L
    (L + C.toLinearMap ∘ₗ D.subtype) J ℓ hcapture C (fun _ ↦ rfl)
    (ContinuousLinearMap.opNorm_le_bound₂ _ hε fun x y ↦ by
      rw [Real.norm_eq_abs]
      exact hCnorm x y)
    hJ hsolveL hκ ha hab Φa Φb hΦa hΦb hresa hresb htGa htGb hβa hβb hΛa hΛb hdet
  refine ⟨μ, hμ, h, hh0, fun x ↦ ?_⟩
  have hx := DFunLike.congr_fun hh x
  rw [← hLf]
  simpa using hx

variable (T : DilationTestSpace 3)
  (hT : ∀ φ, φ ∈ T.carrier ↔ IsSolenoidalTestField φ ∧ IsOddAxisymmetric φ)
  (hTsp : ∀ v ∈ T.space, divergenceCLM v = 0 ∧ v ∈ oddSectorH1)
  {bU : Fin 3 → DerivLp 3 ∞ Set.univ}
  (hbU : ∀ i, (bU i : ℝ^3 → ℝ) =ᵐ[volume] fun x ↦ frozenCandidate.cartesianVelocity x i)

include hT hTsp hbU in
/-- **The determinant route on an interval, on a space of odd test fields.** As
`exists_unstable_eigen_of_fields`, with two reconstructions `Φa`, `Φb` for the weak
linearization plus `a` and `b` times the `L²` form, residuals `δa`, `δb`, amplifications `ta`,
`tb`, margins `1 - θ - δ - ε' t > 0` with the tighter perturbation constant `ε'`, and determinants
`det (1 + ℓ Φ)` of opposite signs: the linearization at the exact profile has an eigenvalue
`λ̃ = -μ` with `a < μ < b` and an odd divergence-free eigenfunction. -/
theorem exists_unstable_eigen_mem_Ioo_of_reconstructions
    (L : T.weightedGraphDomain energyWeight_pos →ₗ[ℝ]
      StrongDual ℝ (T.weighted Frozen.energyWeight))
    (hL : ∀ k x, L k x = T.weightedLinearization energyWeight_pos bU k x)
    (hcap : ∀ k : T.weightedGraphDomain energyWeight_pos,
      (Frozen.oddCapture : ℝ) * ‖(k : T.weighted Frozen.energyWeight)‖ ^ 2 ≤
        L k k + ‖oddCoordinates T energyWeight_pos k‖ ^ 2)
    (hsolve : ∀ μ : ℝ, 0 ≤ μ → ∀ f : StrongDual ℝ (T.weighted Frozen.energyWeight),
      ∃ k : T.weightedGraphDomain energyWeight_pos,
        L k + coordTranspose (oddCoordinates T energyWeight_pos)
              (oddCoordinates T energyWeight_pos k) +
          μ • T.weightedL2Form energyWeight_pos k = f)
    (hsplit : ∃ w₁ w₂, IsExactCorrectionSplit w₁ w₂) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (Φa Φb : EuclideanSpace ℝ (Fin 25) →L[ℝ] T.weighted Frozen.energyWeight)
    (hΦa : ∀ q, Φa q ∈ T.weightedGraphDomain energyWeight_pos)
    (hΦb : ∀ q, Φb q ∈ T.weightedGraphDomain energyWeight_pos) {δa δb ta tb : ℝ}
    (hresa : ∀ h, ‖L ⟨Φa (oddCoordinates T energyWeight_pos h),
          hΦa (oddCoordinates T energyWeight_pos h)⟩ +
        a • T.weightedL2Form energyWeight_pos (Φa (oddCoordinates T energyWeight_pos h)) -
        coordTranspose (oddCoordinates T energyWeight_pos)
          (oddCoordinates T energyWeight_pos h)‖ ≤ δa * ‖h‖)
    (hresb : ∀ h, ‖L ⟨Φb (oddCoordinates T energyWeight_pos h),
          hΦb (oddCoordinates T energyWeight_pos h)⟩ +
        b • T.weightedL2Form energyWeight_pos (Φb (oddCoordinates T energyWeight_pos h)) -
        coordTranspose (oddCoordinates T energyWeight_pos)
          (oddCoordinates T energyWeight_pos h)‖ ≤ δb * ‖h‖)
    (htGa : ∀ h, ‖h + Φa (oddCoordinates T energyWeight_pos h)‖ ≤ ta * ‖h‖)
    (htGb : ∀ h, ‖h + Φb (oddCoordinates T energyWeight_pos h)‖ ≤ tb * ‖h‖)
    (hβa : 0 < (Frozen.oddCapture : ℝ) - δa - epsSharp * ta)
    (hβb : 0 < (Frozen.oddCapture : ℝ) - δb - epsSharp * tb)
    {Λa Λb : Matrix (Fin 25) (Fin 25) ℝ}
    (hΛa : ∀ i j, Λa i j = oddCoordinates T energyWeight_pos (Φa (EuclideanSpace.single j 1)) i)
    (hΛb : ∀ i j, Λb i j = oddCoordinates T energyWeight_pos (Φb (EuclideanSpace.single j 1)) i)
    (hdet : (1 + Λa).det * (1 + Λb).det < 0) :
    ∃ μ ∈ Set.Ioo a b, ∃ v : H, v ≠ 0 ∧ Stationary.divergenceCLM v = 0 ∧
      Nonuniqueness.IsOddAxisymmetric (Stationary.representative v) ∧
      Nonuniqueness.WeakEigenEquation exactProfile μ v := by
  have hcap' : ∀ k : T.weightedGraphDomain energyWeight_pos,
      (1 - (1 - (Frozen.oddCapture : ℝ))) * ‖(k : T.weighted Frozen.energyWeight)‖ ^ 2 ≤
        L k k + ‖oddCoordinates T energyWeight_pos k‖ ^ 2 := fun k ↦ by
    rw [sub_sub_cancel]
    exact hcap k
  have hκ : 0 < 1 - (1 - (Frozen.oddCapture : ℝ)) - epsSharp := by
    rw [sub_sub_cancel]
    linarith [epsSharp_lt_oddCapture]
  have hβa' : 0 < 1 - (1 - (Frozen.oddCapture : ℝ)) - δa - epsSharp * ta := by
    rw [sub_sub_cancel]
    exact hβa
  have hβb' : 0 < 1 - (1 - (Frozen.oddCapture : ℝ)) - δb - epsSharp * tb := by
    rw [sub_sub_cancel]
    exact hβb
  have hε : (0 : ℝ) ≤ epsSharp := by norm_num [epsSharp]
  obtain ⟨μ, hμ, k, hk0, hkx⟩ := exists_mem_Ioo_apply_eq_zero_of_det_mul_neg
    (T.weightedGraphDomain energyWeight_pos) L
    (T.weightedL2Form energyWeight_pos) (oddCoordinates T energyWeight_pos) hcap'
    (exactPerturbation T) (abs_exactPerturbation_le_sharp T hsplit) hε
    (T.weightedL2Form_apply_self_nonneg energyWeight_pos) hsolve hκ ha hab Φa Φb hΦa hΦb
    hresa hresb htGa htGb hβa' hβb' hΛa hΛb hdet
    (fun k x ↦ T.weightedLinearization energyWeight_pos bU k x) hL
  have hmem := hTsp _ ((T.weightedEquiv energyWeight_pos).symm
    (k : T.weighted Frozen.energyWeight)).2
  refine ⟨μ, hμ, oddInclusion T k, ?_, hmem.1, hmem.2, ?_⟩
  · intro hzero
    apply hk0
    have h1 : (T.weightedEquiv energyWeight_pos).symm
        (k : T.weighted Frozen.energyWeight) = 0 := Subtype.ext hzero
    simpa using h1
  · obtain ⟨-, -, -, -, heven⟩ := exactProfile_spec_of_exists hsplit
    exact WeakEigenEquation.of_symmetric_tests heven
      (frozenCandidate.aestronglyMeasurable_add_representative exactCorrection)
      (frozenCandidate.locallyIntegrable_norm_add_representative_sq exactCorrection) hmem.2
      fun ψ hψ hodd ↦ integral_weakEigenDensity_exactProfile_eq_zero T hT hTsp hbU hkx hψ hodd

omit hT hTsp hbU in
/-- **The unstable eigenvalue in an interval**, from two families of 25 odd finite-rank fields.
Let `0 ≤ a ≤ b`. Let the determinant fields of `A` (weights `σA`) reconstruct for `L_Ū + a`,
with amplification `t_a`, residual `δ_a` (the pairing bound of the shifted strong residuals less
the dual fields) and margin `1 - θ - δ_a - ε' t_a > 0`, `ε' = 2.315 · 10⁻⁵`, and likewise those of
`B` for `L_Ū + b`. If the determinants `det (1 + Λ)` of the two families have opposite signs, the
linearization at the exact profile has an eigenvalue `λ̃ = -μ` with `a < μ < b` and a nonzero
divergence-free odd axisymmetric eigenfunction in `H¹(ℝ³)³`. -/
theorem exists_unstable_eigen_mem_Ioo_of_fields {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {M₁ L₁ M₂ L₂ : ℕ} (A : Fin 25 → OddCoefficients M₁ L₁)
    (hA : ∀ j, (A j).scale = frozenCandidate.scale) (σA : Fin 25 → ℝ)
    (B : Fin 25 → OddCoefficients M₂ L₂)
    (hB : ∀ j, (B j).scale = frozenCandidate.scale) (σB : Fin 25 → ℝ)
    {δa ta δb tb : ℝ} (hδa : 0 ≤ δa) (hδb : 0 ≤ δb)
    (htGa : ∀ h : oddTests.weighted Frozen.energyWeight,
      ‖h + reconstruction (determinantField A hA σA) (oddCoordinates oddTests energyWeight_pos h)‖ ≤
        ta * ‖h‖)
    (htGb : ∀ h : oddTests.weighted Frozen.energyWeight,
      ‖h + reconstruction (determinantField B hB σB) (oddCoordinates oddTests energyWeight_pos h)‖ ≤
        tb * ‖h‖)
    (hresa : ∃ p : ℝ, ∀ h x : oddTests.weighted Frozen.energyWeight,
      |⟪∑ j, oddCoordinates oddTests energyWeight_pos h j •
          (massField (shiftedResidual A σA a p j) (memLp_shiftedResidual A hA σA a p j) -
            massField (oddDualField j) (memLp_oddDualField j)),
        oddTests.weightedMass energyWeight_pos x⟫| ≤ δa * ‖h‖ * ‖x‖)
    (hresb : ∃ p : ℝ, ∀ h x : oddTests.weighted Frozen.energyWeight,
      |⟪∑ j, oddCoordinates oddTests energyWeight_pos h j •
          (massField (shiftedResidual B σB b p j) (memLp_shiftedResidual B hB σB b p j) -
            massField (oddDualField j) (memLp_oddDualField j)),
        oddTests.weightedMass energyWeight_pos x⟫| ≤ δb * ‖h‖ * ‖x‖)
    (hβa : 0 < (Frozen.oddCapture : ℝ) - δa - epsSharp * ta)
    (hβb : 0 < (Frozen.oddCapture : ℝ) - δb - epsSharp * tb)
    (hdet : (1 + Determinant.coordinateMatrix oddTests energyWeight_pos oddDualField
        memLp_oddDualField (determinantField A hA σA)).det *
      (1 + Determinant.coordinateMatrix oddTests energyWeight_pos oddDualField
        memLp_oddDualField (determinantField B hB σB)).det < 0) :
    ∃ μ ∈ Set.Ioo a b, ∃ v : H, v ≠ 0 ∧ Stationary.divergenceCLM v = 0 ∧
      Nonuniqueness.IsOddAxisymmetric (Stationary.representative v) ∧
      Nonuniqueness.WeakEigenEquation exactProfile μ v := by
  have hTc : ∀ ψ ∈ oddTests.carrier, IsSolenoidalTestField ψ ∧ IsOddAxisymmetric ψ :=
    fun ψ hψ ↦ oddTests_mem hψ
  obtain ⟨pa, hpa⟩ := hresa
  obtain ⟨pb, hpb⟩ := hresb
  have hcap := capture_weightedGraphDomain oddTests inferInstance frozen_fluid_compensation hTc
  have hsolve :=
    exists_weightedLinearization_add_eq oddTests inferInstance frozen_fluid_compensation hTc
  have hra := norm_shifted_reconstruction_sub_le A hA σA a pa hδa hpa
  have hrb := norm_shifted_reconstruction_sub_le B hB σB b pb hδb hpb
  have hΛa := Determinant.coordinateMatrix_eq oddTests energyWeight_pos oddDualField
    memLp_oddDualField (determinantField A hA σA)
  have hΛb := Determinant.coordinateMatrix_eq oddTests energyWeight_pos oddDualField
    memLp_oddDualField (determinantField B hB σB)
  exact exists_unstable_eigen_mem_Ioo_of_reconstructions oddTests
    (fun _ ↦ mem_oddSolenoidalTestSpace_iff)
    (fun v hv ↦ (mem_space_oddSolenoidalTestSpace_iff v).mp hv) frozenLinfty_ae
    (oddTests.weightedLinearization energyWeight_pos frozenLinfty) (fun _ _ ↦ rfl) hcap hsolve
    exists_isExactCorrectionSplit ha hab _ _ _ _ hra hrb htGa htGb hβa hβb hΛa hΛb hdet

end Eigenvalue

end NavierStokes.Nonuniqueness
