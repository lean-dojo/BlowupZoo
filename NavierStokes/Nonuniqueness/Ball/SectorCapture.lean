/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureMatrices
public import NavierStokes.Nonuniqueness.Profile.PublishedCompensationRegularity
public import NavierStokes.Nonuniqueness.Profile.CompensationMaximum
public import NavierStokes.Nonuniqueness.Profile.CompensationMinimum
public import PDE.Fluid.Stokes.Ball.TailBound
public import PDE.Analysis.Operator.FiniteRankCapture
public import PDE.Analysis.Operator.FiniteRankNonlinear

/-!
# Finite-rank capture of the compensation on the ball sectors

On the sector subspace `H = sectorSubmodule 32 odd` of `H¹(B(0, 32))³` the published
compensation `Q` defines the form `Q(f, g) = ∫_{B(0,32)} ⟪Q f, g⟫` (`ballCompensationForm`), next
to the mass form `M` (`ballMassForm`), the gradient form (`ballGradientForm`) and the energy
`E = ∇ + η₂ M` (`sectorEnergyForm 32 η₂`). Its positivity defect `δ_Q`
(`Q ≥ -δ_Q`, `publishedCompensation_quadForm_ge`) makes the shifted form `Q_δ = Q + δ_Q M`
positive semidefinite (`ballShiftedForm_nonneg`), and `λ_max(Q) ≤ 9/2`
(`publishedCompensation_quadForm_le`) gives `Q_δ ≤ (9/2 + δ_Q) M`.

For a trial family `ψ_k ∈ H` whose values are ball modes `φ_k` with roots `α_k`, mutually
orthogonal in `L²(B(0, 32))`, with energy pairings `E(f, ψ_k) = ((α_k / 32)² + η₂) ∫ ⟪f, φ_k⟫`
and with the tail bound of the modes, `sector_capture_of_matrices` is the finite-rank capture
estimate

```text
∫ ⟪Q f, f⟫ - ∑ⱼ (∫ ⟪f, Q ψ̄ⱼ⟫)² / λ̄ⱼ ≤ M₁ ‖∇f‖² + M₂ ‖f‖²,
M₁ = K₅ + K₆ / (1 - ε₄²),   M₂ = η₂ M₁ + ε₃ p₀ / (1 - ε₃),
```

on `B(0, 32)`, for captured modes `ψ̄_j = ∑_k C_kj φ_k`, from four matrix inequalities on the
matrices of `NavierStokes.Nonuniqueness.Ball.CaptureMatrices`: the bound `K₆` on the shifted
compensation of the trial span `Q_δ`-orthogonal to the captured modes (after (4.19)), the one-sided
Gram mismatch `ε₃` of the unshifted `Q` on the captured modes (Lemma 1), the angle bound `ε₄` of
Lemma 2 in the Loewner form `Λ̄⁻¹ Rᵀ E⁻¹ R Λ̄⁻¹ ≤ ε₄² Cᵀ E C` of the residual Gram, and the Gram
bound `g` of `λ̄_j⁻¹ Qψ̄_j` with `p₀ ≥ λ̄_max g`. Here `K₅ = (9/2 + δ_Q) / (η₂ + (100 / 32)²)`. The
proof is `finiteRank_capture_le_of_shift_gram`, a sharp form of the bound of `I₁ + I₂` in the
proof of HWY Lemma 3: the capture runs on the positive semidefinite `Q_δ` while the functional
keeps the published `Q`, and no `δ_Q` enters the constants.

## Implementation notes

Lemma 3 bounds `⟨(L₂ - L_ap) f, f⟩` with `M₁ = K₅ + K₆ / (1 - ε₄)²` and
`M₂ = η₂ M₁ + ε₃ ‖λ_max(Q)‖ + K₇`, where `K₇` comes from the residuals. We bound only the capture
functional of `Q`, which has no residual term; where the residuals enter, as in the correction on
balls (`NavierStokes.Nonuniqueness.Correction.BallCorrection`), they are bounded separately. The
finite-rank lemma we use has `1 / (1 - ε₄²)` in place of `1 / (1 - ε₄)²`, and the one-sided `ε₃`
enters as `ε₃ p₀ / (1 - ε₃)`.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3).
  Lemmas 1 and 2, the proof of Lemma 3 (all in Appendix B), (4.17) to (4.19) and the next display.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open MeasureTheory Metric Matrix PDE.Fluid.Stokes.Ball NavierStokes.SpectralProfile
  PDE.Analysis.Operator
open scoped RealInnerProductSpace ENNReal

/-! ### Multiplication by the compensation on `L²(B(0, 32))` -/

/-- The published compensation as an `L∞` operator field on `B(0, 32)`. -/
def ballCompensationField : Lp (ℝ^3 →L[ℝ] ℝ^3) ∞ (volume.restrict (ball (0 : ℝ^3) 32)) :=
  ((memLp_publishedCompensation_cartesianOperator ∞).restrict (ball (0 : ℝ^3) 32)).toLp
    publishedCompensation.cartesianOperator

/-- Multiplication by the published compensation on `L²(B(0, 32); ℝ³)`. -/
def ballCompensationL2 :
    Lp (ℝ^3) 2 (volume.restrict (ball (0 : ℝ^3) 32)) →L[ℝ]
      Lp (ℝ^3) 2 (volume.restrict (ball (0 : ℝ^3) 32)) :=
  (ContinuousLinearMap.id ℝ (ℝ^3 →L[ℝ] ℝ^3)).holderL (volume.restrict (ball (0 : ℝ^3) 32))
    ∞ 2 2 ballCompensationField

/-- The multiplication by the compensation acts pointwise almost everywhere. -/
theorem ballCompensationL2_ae (F : Lp (ℝ^3) 2 (volume.restrict (ball (0 : ℝ^3) 32))) :
    (ballCompensationL2 F : ℝ^3 → ℝ^3) =ᵐ[volume.restrict (ball (0 : ℝ^3) 32)]
      fun x ↦ publishedCompensation.cartesianOperator x (F x) := by
  have h := (ContinuousLinearMap.id ℝ (ℝ^3 →L[ℝ] ℝ^3)).coeFn_holder (r := 2)
    ballCompensationField F
  filter_upwards [h, ((memLp_publishedCompensation_cartesianOperator ∞).restrict
    (ball (0 : ℝ^3) 32)).coeFn_toLp] with x hx hQ
  rw [show (ballCompensationL2 F : ℝ^3 → ℝ^3) x = _ from hx]
  simp only [ContinuousLinearMap.id_apply]
  rw [show (ballCompensationField : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) x = _ from hQ]

/-- The compensation pairing on the ball as an integral. -/
theorem inner_ballCompensationL2_eq_integral
    (F G : Lp (ℝ^3) 2 (volume.restrict (ball (0 : ℝ^3) 32))) :
    ⟪ballCompensationL2 F, G⟫ =
      ∫ x in ball (0 : ℝ^3) 32, ⟪publishedCompensation.cartesianOperator x (F x), G x⟫ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ballCompensationL2_ae F] with x hx
  rw [hx]

/-- The compensation is pointwise self-adjoint. -/
theorem inner_publishedCompensation_comm (x v w : ℝ^3) :
    ⟪publishedCompensation.cartesianOperator x v, w⟫ =
      ⟪v, publishedCompensation.cartesianOperator x w⟫ := by
  simpa only [ContinuousLinearMap.coe_coe] using
    (isSelfAdjoint_publishedCompensation_cartesianOperator x).isSymmetric v w

/-- Multiplication by the compensation is self-adjoint on `L²(B(0, 32))`. -/
theorem inner_ballCompensationL2_comm
    (F G : Lp (ℝ^3) 2 (volume.restrict (ball (0 : ℝ^3) 32))) :
    ⟪ballCompensationL2 F, G⟫ = ⟪F, ballCompensationL2 G⟫ := by
  rw [inner_ballCompensationL2_eq_integral, real_inner_comm,
    inner_ballCompensationL2_eq_integral]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only
  rw [inner_publishedCompensation_comm, real_inner_comm]

/-- `λ_max(Q) ≤ 9/2` on `L²(B(0, 32))`. -/
theorem inner_ballCompensationL2_self_le
    (F : Lp (ℝ^3) 2 (volume.restrict (ball (0 : ℝ^3) 32))) :
    ⟪ballCompensationL2 F, F⟫ ≤ 9 / 2 * ⟪F, F⟫ := by
  rw [L2.inner_def, L2.inner_def, ← integral_const_mul]
  refine integral_mono_ae (L2.integrable_inner _ _) ((L2.integrable_inner F F).const_mul _) ?_
  filter_upwards [ballCompensationL2_ae F] with x hx
  rw [hx, real_inner_self_eq_norm_sq]
  exact publishedCompensation_quadForm_le x (F x)

/-- `Q ≥ -δ_Q` on `L²(B(0, 32))`. -/
theorem inner_ballCompensationL2_self_ge
    (F : Lp (ℝ^3) 2 (volume.restrict (ball (0 : ℝ^3) 32))) :
    -(Frozen.deltaQ : ℝ) * ⟪F, F⟫ ≤ ⟪ballCompensationL2 F, F⟫ := by
  rw [L2.inner_def, L2.inner_def, ← integral_const_mul]
  refine integral_mono_ae ((L2.integrable_inner F F).const_mul _) (L2.integrable_inner _ _) ?_
  filter_upwards [ballCompensationL2_ae F] with x hx
  rw [hx, real_inner_self_eq_norm_sq]
  exact publishedCompensation_quadForm_ge x (F x)

/-! ### The forms on the sector subspace -/

section Forms

variable (odd : Bool)

/-- The value in `L²(B(0, 32); ℝ³)` of a sector field. -/
def sectorValue :
    sectorSubmodule 32 odd →L[ℝ] Lp (ℝ^3) 2 (volume.restrict (ball (0 : ℝ^3) 32)) :=
  (ballValueCLM 32).comp (sectorSubmodule 32 odd).subtypeL

/-- The weak gradient in `L²(B(0, 32); ℝ⁹)` of a sector field. -/
def sectorGradient :
    sectorSubmodule 32 odd →L[ℝ] Lp (ℝ^(3 * 3)) 2 (volume.restrict (ball (0 : ℝ^3) 32)) :=
  (ballGradientCLM 32).comp (sectorSubmodule 32 odd).subtypeL

/-- The mass form `M(f, g) = ∫_{B(0,32)} ⟪f, g⟫`. -/
def ballMassForm : sectorSubmodule 32 odd →L[ℝ] sectorSubmodule 32 odd →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (sectorValue odd) (sectorValue odd)

/-- The gradient form `∫_{B(0,32)} ∇f : ∇g`. -/
def ballGradientForm : sectorSubmodule 32 odd →L[ℝ] sectorSubmodule 32 odd →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (sectorGradient odd) (sectorGradient odd)

/-- The compensation form `Q(f, g) = ∫_{B(0,32)} ⟪Q f, g⟫`. -/
def ballCompensationForm : sectorSubmodule 32 odd →L[ℝ] sectorSubmodule 32 odd →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (ballCompensationL2.comp (sectorValue odd)) (sectorValue odd)

/-- The shifted compensation form `Q_δ = Q + δ_Q M`. -/
def ballShiftedForm : sectorSubmodule 32 odd →L[ℝ] sectorSubmodule 32 odd →L[ℝ] ℝ :=
  ballCompensationForm odd + (Frozen.deltaQ : ℝ) • ballMassForm odd

variable {odd}

/-- The ball mass form is the L² inner product of the sector values. -/
theorem ballMassForm_apply (f g : sectorSubmodule 32 odd) :
    ballMassForm odd f g = ⟪sectorValue odd f, sectorValue odd g⟫ := by
  simp [ballMassForm]

/-- The ball gradient form is the L² inner product of the sector gradients. -/
theorem ballGradientForm_apply (f g : sectorSubmodule 32 odd) :
    ballGradientForm odd f g = ⟪sectorGradient odd f, sectorGradient odd g⟫ := by
  simp [ballGradientForm]

/-- The compensation form pairs the compensation operator applied to the first sector value with the
second value. -/
theorem ballCompensationForm_apply (f g : sectorSubmodule 32 odd) :
    ballCompensationForm odd f g =
      ⟪ballCompensationL2 (sectorValue odd f), sectorValue odd g⟫ := by
  simp [ballCompensationForm]

/-- The shifted form is the compensation form plus `Frozen.deltaQ` times the mass form. -/
theorem ballShiftedForm_apply (f g : sectorSubmodule 32 odd) :
    ballShiftedForm odd f g =
      ballCompensationForm odd f g + Frozen.deltaQ * ballMassForm odd f g := by
  simp [ballShiftedForm]

/-- The energy form in terms of the sector value and gradient. -/
theorem sectorEnergyForm_eq (η : ℝ) (f g : sectorSubmodule 32 odd) :
    sectorEnergyForm 32 η odd f g = ballGradientForm odd f g + η * ballMassForm odd f g := by
  rw [sectorEnergyForm_apply, ballGradientForm_apply, ballMassForm_apply]
  rfl

/-- The real ball mass form is symmetric. -/
theorem ballMassForm_symm (f g : sectorSubmodule 32 odd) :
    ballMassForm odd f g = ballMassForm odd g f := by
  rw [ballMassForm_apply, ballMassForm_apply, real_inner_comm]

/-- The diagonal mass form equals the squared L² norm of the sector value. -/
theorem ballMassForm_self (f : sectorSubmodule 32 odd) :
    ballMassForm odd f f = ‖sectorValue odd f‖ ^ 2 := by
  rw [ballMassForm_apply, real_inner_self_eq_norm_sq]

/-- The diagonal gradient form equals the squared L² norm of the sector gradient. -/
theorem ballGradientForm_self (f : sectorSubmodule 32 odd) :
    ballGradientForm odd f f = ‖sectorGradient odd f‖ ^ 2 := by
  rw [ballGradientForm_apply, real_inner_self_eq_norm_sq]

/-- The compensation form is symmetric on the sector submodule. -/
theorem ballCompensationForm_symm (f g : sectorSubmodule 32 odd) :
    ballCompensationForm odd f g = ballCompensationForm odd g f := by
  rw [ballCompensationForm_apply, ballCompensationForm_apply, inner_ballCompensationL2_comm,
    real_inner_comm]

/-- The shifted compensation form is symmetric on the sector submodule. -/
theorem ballShiftedForm_symm (f g : sectorSubmodule 32 odd) :
    ballShiftedForm odd f g = ballShiftedForm odd g f := by
  rw [ballShiftedForm_apply, ballShiftedForm_apply, ballCompensationForm_symm, ballMassForm_symm]

/-- The compensation form as an integral over the ball. -/
theorem ballCompensationForm_eq_integral (f g : sectorSubmodule 32 odd) :
    ballCompensationForm odd f g = ∫ x in ball (0 : ℝ^3) 32,
      ⟪publishedCompensation.cartesianOperator x (sectorValue odd f x), sectorValue odd g x⟫ := by
  rw [ballCompensationForm_apply, inner_ballCompensationL2_eq_integral]

/-- The shifted compensation form is positive semidefinite. -/
theorem ballShiftedForm_nonneg (f : sectorSubmodule 32 odd) : 0 ≤ ballShiftedForm odd f f := by
  rw [ballShiftedForm_apply, ballCompensationForm_apply, ballMassForm_apply]
  linarith [inner_ballCompensationL2_self_ge (sectorValue odd f)]

/-- The shifted compensation form is at most `(9/2 + δ_Q) M`. -/
theorem ballShiftedForm_le (f : sectorSubmodule 32 odd) :
    ballShiftedForm odd f f ≤ (9 / 2 + Frozen.deltaQ) * ballMassForm odd f f := by
  rw [ballShiftedForm_apply, ballCompensationForm_apply, ballMassForm_apply]
  linarith [inner_ballCompensationL2_self_le (sectorValue odd f)]

/-- The ball mass form is nonnegative on its diagonal. -/
theorem ballMassForm_nonneg (f : sectorSubmodule 32 odd) : 0 ≤ ballMassForm odd f f := by
  rw [ballMassForm_self]
  positivity

/-- For nonnegative gradient weight, the sector energy form is nonnegative on its diagonal. -/
theorem sectorEnergyForm_nonneg {η : ℝ} (hη : 0 ≤ η) (f : sectorSubmodule 32 odd) :
    0 ≤ sectorEnergyForm 32 η odd f f := by
  rw [sectorEnergyForm_eq, ballGradientForm_self, ballMassForm_self]
  positivity

end Forms


/-! ### Trial families of ball modes -/

section Trial

variable {odd : Bool} {N m : ℕ}

/-- A trial family of ball modes in the sector subspace: fields `ψ_k` whose values are the
functions `φ_k`, mutually orthogonal in `L²(B(0, 32))`, weak eigenfunctions of the Neumann-type
Stokes problem with eigenvalues `(α_k / 32)²` (so `E(f, ψ_k) = ((α_k / 32)² + η₂) ∫ ⟪f, φ_k⟫`),
and complete below the cut in the sense of the tail bound
`‖f‖² ≤ (η₂ + (100 / 32)²)⁻¹ E(f, f)` for `f` energy-orthogonal to the family. -/
structure IsBallTrialFamily (ψ : Fin N → sectorSubmodule 32 odd) (φ : Fin N → ℝ^3 → ℝ^3)
    (α : Fin N → ℝ) : Prop where
  /-- Each H¹ trial field ψ_k is represented almost everywhere on B(0,32) by the chosen field
  φ_k. -/
  value : ∀ k, (sectorValue odd (ψ k) : ℝ^3 → ℝ^3) =ᵐ[volume.restrict (ball (0 : ℝ^3) 32)] φ k
  /-- The energy pairing with ψ_k is ((α_k / 32)² + η₂) times the ball L² pairing with φ_k, at
  the frozen η₂. -/
  energy : ∀ f k, sectorEnergyForm 32 Frozen.eta2 odd f (ψ k) =
    ((α k / 32) ^ 2 + Frozen.eta2) * ∫ x in ball (0 : ℝ^3) 32, ⟪sectorValue odd f x, φ k x⟫
  /-- Distinct chosen fields φ_k and φ_l have zero mass pairing over B(0,32). -/
  orthogonal : ∀ k l, k ≠ l → ballMassMatrix φ k l = 0
  /-- Energy-orthogonality to all trials bounds the squared L² norm by E(f,f) / (η₂ +
  (100/32)²), at the frozen η₂. -/
  tail : ∀ f, (∀ k, sectorEnergyForm 32 Frozen.eta2 odd f (ψ k) = 0) →
    ‖sectorValue odd f‖ ^ 2 ≤
      ((Frozen.eta2 : ℝ) + (100 / 32) ^ 2)⁻¹ * sectorEnergyForm 32 Frozen.eta2 odd f f

/-- The value of a combination of trial fields is the combination of their values. -/
theorem sectorValue_sum_smul_ae (ψ : Fin N → sectorSubmodule 32 odd) (φ : Fin N → ℝ^3 → ℝ^3)
    (hψ : ∀ k, (sectorValue odd (ψ k) : ℝ^3 → ℝ^3) =ᵐ[volume.restrict (ball (0 : ℝ^3) 32)] φ k)
    (c : Fin N → ℝ) :
    (sectorValue odd (∑ k, c k • ψ k) : ℝ^3 → ℝ^3) =ᵐ[volume.restrict (ball (0 : ℝ^3) 32)]
      fun x ↦ ∑ k, c k • φ k x := by
  rw [map_sum]
  have hk : ∀ᵐ x ∂(volume.restrict (ball (0 : ℝ^3) 32)), ∀ k,
      (sectorValue odd (c k • ψ k) : ℝ^3 → ℝ^3) x = c k • φ k x := by
    refine ae_all_iff.mpr fun k ↦ ?_
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul (c k) (sectorValue odd (ψ k)), hψ k] with x h1 h2
    rw [h1, Pi.smul_apply, h2]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun k ↦ sectorValue odd (c k • ψ k), hk]
    with x h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun k _ ↦ h2 k

/-- The compensation matrix of the trial fields is that of their values. -/
theorem formMatrix_ballCompensationForm (ψ : Fin N → sectorSubmodule 32 odd)
    (φ : Fin N → ℝ^3 → ℝ^3)
    (hψ : ∀ k, (sectorValue odd (ψ k) : ℝ^3 → ℝ^3) =ᵐ[volume.restrict (ball (0 : ℝ^3) 32)] φ k) :
    formMatrix (ballCompensationForm odd) ψ ψ = ballCompensationMatrix φ := by
  ext k l
  rw [formMatrix_apply, ballCompensationForm_eq_integral, ballCompensationMatrix, Matrix.of_apply]
  refine integral_congr_ae ?_
  filter_upwards [hψ k, hψ l] with x hk hl
  rw [hk, hl, inner_publishedCompensation_comm]

/-- The mass matrix of the trial fields is that of their values. -/
theorem formMatrix_ballMassForm (ψ : Fin N → sectorSubmodule 32 odd) (φ : Fin N → ℝ^3 → ℝ^3)
    (hψ : ∀ k, (sectorValue odd (ψ k) : ℝ^3 → ℝ^3) =ᵐ[volume.restrict (ball (0 : ℝ^3) 32)] φ k) :
    formMatrix (ballMassForm odd) ψ ψ = ballMassMatrix φ := by
  ext k l
  rw [formMatrix_apply, ballMassForm_apply, L2.inner_def, ballMassMatrix, Matrix.of_apply]
  refine integral_congr_ae ?_
  filter_upwards [hψ k, hψ l] with x hk hl
  rw [hk, hl]

/-- The shifted compensation matrix of the trial fields. -/
theorem formMatrix_ballShiftedForm (ψ : Fin N → sectorSubmodule 32 odd) (φ : Fin N → ℝ^3 → ℝ^3)
    (hψ : ∀ k, (sectorValue odd (ψ k) : ℝ^3 → ℝ^3) =ᵐ[volume.restrict (ball (0 : ℝ^3) 32)] φ k) :
    formMatrix (ballShiftedForm odd) ψ ψ = ballShiftedMatrix φ := by
  rw [ballShiftedMatrix, ← formMatrix_ballCompensationForm ψ φ hψ,
    ← formMatrix_ballMassForm ψ φ hψ]
  ext k l
  simp [formMatrix_apply, ballShiftedForm_apply]

/-- The energy matrix of a trial family is the diagonal matrix of its energy weights. -/
theorem IsBallTrialFamily.formMatrix_sectorEnergyForm {ψ : Fin N → sectorSubmodule 32 odd}
    {φ : Fin N → ℝ^3 → ℝ^3} {α : Fin N → ℝ} (hT : IsBallTrialFamily ψ φ α) :
    formMatrix (sectorEnergyForm 32 Frozen.eta2 odd) ψ ψ = diagonal (ballEnergyWeight α φ) := by
  ext k l
  have hkl : ∫ x in ball (0 : ℝ^3) 32, ⟪sectorValue odd (ψ k) x, φ l x⟫ =
      ballMassMatrix φ k l := by
    rw [ballMassMatrix, Matrix.of_apply]
    refine integral_congr_ae ?_
    filter_upwards [hT.value k] with x hk
    rw [hk]
  rw [formMatrix_apply, hT.energy, hkl]
  by_cases h : k = l
  · subst h
    rw [diagonal_apply_eq, ballEnergyWeight]
  · rw [hT.orthogonal k l h, diagonal_apply_ne _ h, mul_zero]

/-- The quadratic form of a diagonal form matrix. -/
theorem form_sum_smul_self_of_formMatrix_eq_diagonal {H : Type*} [AddCommGroup H] [Module ℝ H]
    [TopologicalSpace H] (B : H →L[ℝ] H →L[ℝ] ℝ) (ψ : Fin N → H) (e : Fin N → ℝ)
    (hB : formMatrix B ψ ψ = diagonal e) (z : Fin N → ℝ) :
    B (∑ k, z k • ψ k) (∑ k, z k • ψ k) = ∑ k, e k * z k ^ 2 := by
  rw [form_sum_smul_sum_smul, hB]
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- A combination of captured modes is the trial combination with coefficients `C d`. -/
theorem sum_smul_capturedMode {H : Type*} [AddCommGroup H] [Module ℝ H] (ψ : Fin N → H)
    (C : Matrix (Fin N) (Fin m) ℝ) (d : Fin m → ℝ) :
    ∑ j, d j • capturedMode ψ C j = ∑ k, (C *ᵥ d) k • ψ k := by
  simp only [capturedMode, Finset.smul_sum, smul_smul, mulVec, dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]

/-- `cᵀ (P D Pᵀ) c = ∑ⱼ wⱼ ((cᵀ P)ⱼ)²` for a diagonal `D = diag w`. -/
theorem dotProduct_mul_diagonal_mul_transpose_mulVec (P : Matrix (Fin N) (Fin m) ℝ)
    (w : Fin m → ℝ) (c : Fin N → ℝ) :
    c ⬝ᵥ ((P * diagonal w * Pᵀ) *ᵥ c) = ∑ j, w j * (c ᵥ* P) j ^ 2 := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose, dotProduct_mulVec]
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- `dᵀ (Cᵀ A C) d = (C d)ᵀ A (C d)`. -/
theorem dotProduct_transpose_mul_mul_mulVec (A : Matrix (Fin N) (Fin N) ℝ)
    (C : Matrix (Fin N) (Fin m) ℝ) (d : Fin m → ℝ) :
    d ⬝ᵥ ((Cᵀ * A * C) *ᵥ d) = (C *ᵥ d) ⬝ᵥ (A *ᵥ (C *ᵥ d)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

end Trial

/-! ### The four certificate hypotheses in form language -/

section Certificates

variable {odd : Bool} {N m : ℕ} {ψ : Fin N → sectorSubmodule 32 odd} {φ : Fin N → ℝ^3 → ℝ^3}
  {α : Fin N → ℝ}

/-- The residual identities of the generalized eigenproblem on the trial span. With
`r_j = ∑_k (R_kj / e_k) ψ_k` for the residual coefficients `R = A_δ C - E C Λ̄` and the diagonal
energy weights `e_k`, `Q_δ(ψ̄_j, v) = λ̄_j E(ψ̄_j, v) + E(r_j, v)` for every `v` in the span of the
trial fields. A trial field of zero mass carries no residual: its shifted compensation pairings
vanish by Cauchy–Schwarz. -/
theorem IsBallTrialFamily.ballShiftedForm_capturedMode_eq (hT : IsBallTrialFamily ψ φ α)
    (C : Matrix (Fin N) (Fin m) ℝ) (μ : Fin m → ℝ) (j : Fin m) :
    ∀ v ∈ Submodule.span ℝ (Set.range ψ),
      ballShiftedForm odd (capturedMode ψ C j) v =
        μ j * sectorEnergyForm 32 Frozen.eta2 odd (capturedMode ψ C j) v +
          sectorEnergyForm 32 Frozen.eta2 odd
            (∑ k, (ballResidualMatrix α φ C μ k j / ballEnergyWeight α φ k) • ψ k) v := by
  have hA : ∀ k l, ballShiftedForm odd (ψ k) (ψ l) = ballShiftedMatrix φ k l := fun k l ↦ by
    rw [← formMatrix_ballShiftedForm ψ φ hT.value, formMatrix_apply]
  have hD : ∀ k l, sectorEnergyForm 32 Frozen.eta2 odd (ψ k) (ψ l) =
      diagonal (ballEnergyWeight α φ) k l := fun k l ↦ by
    rw [← hT.formMatrix_sectorEnergyForm, formMatrix_apply]
  have hAsymm : ∀ k l, ballShiftedMatrix φ k l = ballShiftedMatrix φ l k := fun k l ↦ by
    rw [← hA, ← hA, ballShiftedForm_symm]
  have hdiag : ∀ (z : Fin N → ℝ) (l : Fin N),
      ∑ k, z k * diagonal (ballEnergyWeight α φ) k l = z l * ballEnergyWeight α φ l := by
    intro z l
    rw [Finset.sum_eq_single l (fun k _ hk ↦ by rw [diagonal_apply_ne _ hk, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ l) h), diagonal_apply_eq]
  have hR : ∀ l, ballResidualMatrix α φ C μ l j =
      ∑ k, ballShiftedMatrix φ l k * C k j - ballEnergyWeight α φ l * C l j * μ j := by
    intro l
    rw [ballResidualMatrix, Matrix.sub_apply, mul_diagonal, diagonal_mul, Matrix.mul_apply]
  have hzero : ∀ l, ballEnergyWeight α φ l = 0 → ∀ k, ballShiftedMatrix φ k l = 0 := by
    intro l hl k
    have hw : 0 < (α l / 32) ^ 2 + (Frozen.eta2 : ℝ) := by
      have : (0 : ℝ) < Frozen.eta2 := by norm_num [Frozen.eta2]
      positivity
    have hm : ballMassForm odd (ψ l) (ψ l) = 0 := by
      rw [← formMatrix_apply (ballMassForm odd), formMatrix_ballMassForm ψ φ hT.value]
      exact (mul_eq_zero.mp hl).resolve_left hw.ne'
    have hq : ballShiftedForm odd (ψ l) (ψ l) = 0 := by
      have h1 := ballShiftedForm_le (ψ l)
      rw [hm, mul_zero] at h1
      exact le_antisymm h1 (ballShiftedForm_nonneg _)
    have hcs := form_sq_le (ballShiftedForm odd) ballShiftedForm_symm ballShiftedForm_nonneg
      (ψ k) (ψ l)
    rw [hq, mul_zero] at hcs
    rw [← hA]
    exact pow_eq_zero_iff (n := 2) two_ne_zero |>.mp (le_antisymm hcs (sq_nonneg _))
  have hpoint : ∀ l, ballShiftedForm odd (capturedMode ψ C j) (ψ l) =
      μ j * sectorEnergyForm 32 Frozen.eta2 odd (capturedMode ψ C j) (ψ l) +
        sectorEnergyForm 32 Frozen.eta2 odd
          (∑ k, (ballResidualMatrix α φ C μ k j / ballEnergyWeight α φ k) • ψ k) (ψ l) := by
    intro l
    unfold capturedMode
    rw [form_sum_smul_left, form_sum_smul_left, form_sum_smul_left]
    simp only [hA, hD, hdiag]
    by_cases hl : ballEnergyWeight α φ l = 0
    · simp only [hl, div_zero, mul_zero, add_zero, hzero l hl, Finset.sum_const_zero]
    · rw [div_mul_cancel₀ _ hl, hR l]
      have : ∑ k, C k j * ballShiftedMatrix φ k l = ∑ k, ballShiftedMatrix φ l k * C k j :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hAsymm, mul_comm]
      rw [this]
      ring
  intro v hv
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv
  rw [form_sum_smul_right, form_sum_smul_right, form_sum_smul_right, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hpoint l]
  ring

/-- The energy of a combination of the residuals `r_j = ∑_k (R_kj / e_k) ψ_k`. -/
theorem IsBallTrialFamily.sectorEnergyForm_residual_sum (hT : IsBallTrialFamily ψ φ α)
    (C : Matrix (Fin N) (Fin m) ℝ) (μ : Fin m → ℝ) (a : Fin m → ℝ) :
    sectorEnergyForm 32 Frozen.eta2 odd
        (∑ j, a j • ∑ k, (ballResidualMatrix α φ C μ k j / ballEnergyWeight α φ k) • ψ k)
        (∑ j, a j • ∑ k, (ballResidualMatrix α φ C μ k j / ballEnergyWeight α φ k) • ψ k) =
      ∑ k, (∑ j, ballResidualMatrix α φ C μ k j * a j) ^ 2 / ballEnergyWeight α φ k := by
  have hsum : ∑ j, a j • ∑ k, (ballResidualMatrix α φ C μ k j / ballEnergyWeight α φ k) • ψ k =
      ∑ k, ((∑ j, ballResidualMatrix α φ C μ k j * a j) / ballEnergyWeight α φ k) • ψ k := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_smul, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, form_sum_smul_self_of_formMatrix_eq_diagonal _ ψ _ hT.formMatrix_sectorEnergyForm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : ballEnergyWeight α φ k = 0
  · simp [hk]
  · field_simp

/-- The bound `K₆` on the trial span (paper (4.19)) from the matrix inequality after it, in the
form `K₆ E - A_δ + (A_δ C) Λ̄⁻¹ (A_δ C)ᵀ ⪰ 0`. -/
theorem IsBallTrialFamily.capture_bound (hT : IsBallTrialFamily ψ φ α)
    (C : Matrix (Fin N) (Fin m) ℝ) (μ : Fin m → ℝ) {K₆ : ℝ}
    (hK₆ : ∀ c : Fin N → ℝ, 0 ≤ c ⬝ᵥ ((K₆ • diagonal (ballEnergyWeight α φ) - ballShiftedMatrix φ +
      (ballShiftedMatrix φ * C) * diagonal (fun j ↦ (μ j)⁻¹) * (ballShiftedMatrix φ * C)ᵀ) *ᵥ c)) :
    ∀ u ∈ Submodule.span ℝ (Set.range ψ), (∀ j, ballShiftedForm odd u (capturedMode ψ C j) = 0) →
      ballShiftedForm odd u u ≤ K₆ * sectorEnergyForm 32 Frozen.eta2 odd u u := by
  refine capture_bound_of_matrix _ _ ψ C μ fun c ↦ ?_
  have h := hK₆ c
  rw [formMatrix_ballShiftedForm ψ φ hT.value, hT.formMatrix_sectorEnergyForm]
  simp only [add_mulVec, sub_mulVec, smul_mulVec, dotProduct_add, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, dotProduct_mul_diagonal_mul_transpose_mulVec] at h
  have hs : ∑ j, (c ᵥ* (ballShiftedMatrix φ * Matrix.of C)) j ^ 2 / μ j =
      ∑ j, (μ j)⁻¹ * (c ᵥ* (ballShiftedMatrix φ * C)) j ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [div_eq_inv_mul]; rfl
  rw [hs]
  linarith

/-- The angle bound `ε₄` of Lemma 2 from the Loewner bound
`Λ̄⁻¹ Rᵀ E⁻¹ R Λ̄⁻¹ ≤ ε₄² Cᵀ E C` on the residual Gram matrix. -/
theorem IsBallTrialFamily.angle_bound (hT : IsBallTrialFamily ψ φ α)
    (C : Matrix (Fin N) (Fin m) ℝ) (μ : Fin m → ℝ) (hμ : ∀ j, μ j ≠ 0) {ε₄ : ℝ}
    (hε₄ : ∀ b : Fin m → ℝ,
      ∑ k, (∑ j, ballResidualMatrix α φ C μ k j * (b j / μ j)) ^ 2 / ballEnergyWeight α φ k ≤
        ε₄ ^ 2 * ∑ k, ballEnergyWeight α φ k * (C *ᵥ b) k ^ 2) :
    ∀ g ∈ Submodule.span ℝ (Set.range (capturedMode ψ C)),
      ∀ u ∈ Submodule.span ℝ (Set.range ψ),
        (∀ j, ballShiftedForm odd u (capturedMode ψ C j) = 0) →
          sectorEnergyForm 32 Frozen.eta2 odd g u ^ 2 ≤
            ε₄ ^ 2 * sectorEnergyForm 32 Frozen.eta2 odd g g *
              sectorEnergyForm 32 Frozen.eta2 odd u u := by
  have hη : (0 : ℝ) ≤ Frozen.eta2 := by norm_num [Frozen.eta2]
  refine form_sq_le_of_residual _ (ballShiftedForm odd) (Submodule.span ℝ (Set.range ψ))
    (capturedMode ψ C) (fun j ↦ ∑ k, (ballResidualMatrix α φ C μ k j /
      ballEnergyWeight α φ k) • ψ k) μ sectorEnergyForm_symm (sectorEnergyForm_nonneg hη)
    ballShiftedForm_symm hμ (hT.ballShiftedForm_capturedMode_eq C μ) fun b ↦ ?_
  rw [hT.sectorEnergyForm_residual_sum C μ, sum_smul_capturedMode,
    form_sum_smul_self_of_formMatrix_eq_diagonal _ ψ _ hT.formMatrix_sectorEnergyForm]
  exact hε₄ b

/-- The one-sided Gram mismatch `ε₃` (paper Lemma 1) for the unshifted compensation, from
`Cᵀ A C ⪰ (1 - ε₃) Λ̄`. -/
theorem IsBallTrialFamily.gram_lower (hT : IsBallTrialFamily ψ φ α)
    (C : Matrix (Fin N) (Fin m) ℝ) (μ : Fin m → ℝ) {ε₃ : ℝ}
    (hε₃ : ∀ d : Fin m → ℝ,
      0 ≤ d ⬝ᵥ ((Cᵀ * ballCompensationMatrix φ * C - (1 - ε₃) • diagonal μ) *ᵥ d))
    (d : Fin m → ℝ) :
    (1 - ε₃) * ∑ j, μ j * d j ^ 2 ≤
      ballCompensationForm odd (∑ j, d j • capturedMode ψ C j) (∑ j, d j • capturedMode ψ C j) := by
  have h := hε₃ d
  have hs : d ⬝ᵥ (diagonal μ *ᵥ d) = ∑ j, μ j * d j ^ 2 := by
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [sub_mulVec, dotProduct_sub, dotProduct_transpose_mul_mul_mulVec, smul_mulVec,
    dotProduct_smul, hs, smul_eq_mul] at h
  rw [sum_smul_capturedMode, form_sum_smul_sum_smul, formMatrix_ballCompensationForm ψ φ hT.value]
  linarith

/-- The value of a captured mode is the combination `ψ̄_j = ∑_k C_kj φ_k`. -/
theorem IsBallTrialFamily.sectorValue_capturedMode_ae (hT : IsBallTrialFamily ψ φ α)
    (C : Matrix (Fin N) (Fin m) ℝ) (ψbar : Fin m → ℝ^3 → ℝ^3)
    (hψbar : ∀ j x, ψbar j x = ∑ k, C k j • φ k x) (j : Fin m) :
    (sectorValue odd (capturedMode ψ C j) : ℝ^3 → ℝ^3)
      =ᵐ[volume.restrict (ball (0 : ℝ^3) 32)] ψbar j := by
  filter_upwards [sectorValue_sum_smul_ae ψ φ hT.value fun k ↦ C k j] with x hx
  rw [hψbar]
  exact hx

/-- The finite-rank functional against a captured mode as a ball integral. -/
theorem IsBallTrialFamily.ballCompensationForm_capturedMode (hT : IsBallTrialFamily ψ φ α)
    (C : Matrix (Fin N) (Fin m) ℝ) (ψbar : Fin m → ℝ^3 → ℝ^3)
    (hψbar : ∀ j x, ψbar j x = ∑ k, C k j • φ k x) (f : sectorSubmodule 32 odd) (j : Fin m) :
    ballCompensationForm odd f (capturedMode ψ C j) = ∫ x in ball (0 : ℝ^3) 32,
      ⟪sectorValue odd f x, publishedCompensation.cartesianOperator x (ψbar j x)⟫ := by
  rw [ballCompensationForm_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hT.sectorValue_capturedMode_ae C ψbar hψbar j] with x hx
  rw [hx, inner_publishedCompensation_comm]

/-- The Bessel bound `p₀` of the finite-rank functional from the Gram bound `g` of
`q_j = λ̄_j⁻¹ Qψ̄_j` and `λ̄_j ≤ λ̄_max`, with `p₀ ≥ λ̄_max g`. -/
theorem IsBallTrialFamily.sum_sq_div_le (hT : IsBallTrialFamily ψ φ α)
    (C : Matrix (Fin N) (Fin m) ℝ) (μ : Fin m → ℝ) (ψbar : Fin m → ℝ^3 → ℝ^3)
    (hψbar : ∀ j x, ψbar j x = ∑ k, C k j • φ k x) {g μmax p₀ : ℝ} (hμ : ∀ j, 0 < μ j)
    (hμmax : ∀ j, μ j ≤ μmax) (hμmax0 : 0 ≤ μmax) (hp₀ : μmax * g ≤ p₀) (hg : 0 ≤ g)
    (hgram : ∀ c : Fin m → ℝ, c ⬝ᵥ (ballProjectionGram ψbar μ *ᵥ c) ≤ g * ∑ j, c j ^ 2)
    (f : sectorSubmodule 32 odd) :
    ∑ j, ballCompensationForm odd f (capturedMode ψ C j) ^ 2 / μ j ≤
      p₀ * ballMassForm odd f f := by
  obtain ⟨q, hq⟩ : ∃ q : Fin m → Lp (ℝ^3) 2 (volume.restrict (ball (0 : ℝ^3) 32)),
      ∀ j, q j = (μ j)⁻¹ • ballCompensationL2 (sectorValue odd (capturedMode ψ C j)) :=
    ⟨_, fun _ ↦ rfl⟩
  have hqgram : Matrix.gram ℝ q = ballProjectionGram ψbar μ := by
    ext i j
    rw [Matrix.gram_apply, ballProjectionGram, Matrix.of_apply, hq, hq, real_inner_smul_left,
      real_inner_smul_right, L2.inner_def]
    have hint : ∫ x in ball (0 : ℝ^3) 32,
        ⟪(ballCompensationL2 (sectorValue odd (capturedMode ψ C i)) : ℝ^3 → ℝ^3) x,
          (ballCompensationL2 (sectorValue odd (capturedMode ψ C j)) : ℝ^3 → ℝ^3) x⟫ =
        ∫ x in ball (0 : ℝ^3) 32, ⟪publishedCompensation.cartesianOperator x (ψbar i x),
          publishedCompensation.cartesianOperator x (ψbar j x)⟫ := by
      refine integral_congr_ae ?_
      filter_upwards [ballCompensationL2_ae (sectorValue odd (capturedMode ψ C i)),
        ballCompensationL2_ae (sectorValue odd (capturedMode ψ C j)),
        hT.sectorValue_capturedMode_ae C ψbar hψbar i,
        hT.sectorValue_capturedMode_ae C ψbar hψbar j] with x h1 h2 h3 h4
      rw [h1, h2, h3, h4]
    rw [hint, div_eq_mul_inv, mul_inv]
    ring
  have hpair : ∀ j, ballCompensationForm odd f (capturedMode ψ C j) =
      μ j * ⟪q j, sectorValue odd f⟫ := by
    intro j
    rw [ballCompensationForm_apply, inner_ballCompensationL2_comm, hq, real_inner_smul_left,
      real_inner_comm (sectorValue odd f), ← mul_assoc, mul_inv_cancel₀ (hμ j).ne', one_mul]
  have hbessel := PDE.Analysis.sum_sq_inner_le_of_gram_le q hg
    (by rw [hqgram]; exact hgram) (sectorValue odd f)
  calc ∑ j, ballCompensationForm odd f (capturedMode ψ C j) ^ 2 / μ j
      = ∑ j, μ j * ⟪q j, sectorValue odd f⟫ ^ 2 := Finset.sum_congr rfl fun j _ ↦ by
        rw [hpair]
        field_simp [(hμ j).ne']
    _ ≤ ∑ j, μmax * ⟪q j, sectorValue odd f⟫ ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hμmax j) (sq_nonneg _)
    _ = μmax * ∑ j, ⟪q j, sectorValue odd f⟫ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ μmax * (g * ‖sectorValue odd f‖ ^ 2) := mul_le_mul_of_nonneg_left hbessel hμmax0
    _ ≤ p₀ * ballMassForm odd f f := by
        rw [ballMassForm_self, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hp₀ (sq_nonneg _)

end Certificates

/-! ### The capture estimate on the sector subspace -/

/-- **Finite-rank capture on the ball sector** from the matrix certificates: for a trial family
of ball modes, coefficient columns `C`, approximate eigenvalues `λ̄_j ∈ (0, λ̄_max]` and captured
modes `ψ̄_j = ∑_k C_kj φ_k`, the four certificate inequalities give
`∫ ⟪Q f, f⟫ - ∑ⱼ (∫ ⟪f, Q ψ̄ⱼ⟫)² / λ̄ⱼ ≤ M₁ ‖∇f‖² + M₂ ‖f‖²` on `B(0, 32)` with
`M₁ = K₅ + K₆ / (1 - ε₄²)` and `M₂ = η₂ M₁ + ε₃ p₀ / (1 - ε₃)`. -/
theorem sector_capture_of_matrices {odd : Bool} {N m : ℕ} {ψ : Fin N → sectorSubmodule 32 odd}
    {φ : Fin N → ℝ^3 → ℝ^3} {α : Fin N → ℝ} (hT : IsBallTrialFamily ψ φ α)
    (C : Matrix (Fin N) (Fin m) ℝ) (μ : Fin m → ℝ) (ψbar : Fin m → ℝ^3 → ℝ^3)
    (hψbar : ∀ j x, ψbar j x = ∑ k, C k j • φ k x)
    {K₆ ε₃ ε₄ g μmax p₀ : ℝ} (hμ : ∀ j, 0 < μ j) (hμmax : ∀ j, μ j ≤ μmax) (hμmax0 : 0 ≤ μmax)
    (hp₀ : μmax * g ≤ p₀) (hK₆0 : 0 ≤ K₆) (hε₃0 : 0 ≤ ε₃) (hε₃1 : ε₃ < 1) (hε₄1 : ε₄ ^ 2 < 1)
    (hg : 0 ≤ g)
    (hK₆ : ∀ c : Fin N → ℝ, 0 ≤ c ⬝ᵥ ((K₆ • diagonal (ballEnergyWeight α φ) - ballShiftedMatrix φ +
      (ballShiftedMatrix φ * C) * diagonal (fun j ↦ (μ j)⁻¹) * (ballShiftedMatrix φ * C)ᵀ) *ᵥ c))
    (hε₃ : ∀ d : Fin m → ℝ,
      0 ≤ d ⬝ᵥ ((Cᵀ * ballCompensationMatrix φ * C - (1 - ε₃) • diagonal μ) *ᵥ d))
    (hε₄ : ∀ b : Fin m → ℝ,
      ∑ k, (∑ j, ballResidualMatrix α φ C μ k j * (b j / μ j)) ^ 2 / ballEnergyWeight α φ k ≤
        ε₄ ^ 2 * ∑ k, ballEnergyWeight α φ k * (C *ᵥ b) k ^ 2)
    (hgram : ∀ c : Fin m → ℝ, c ⬝ᵥ (ballProjectionGram ψbar μ *ᵥ c) ≤ g * ∑ j, c j ^ 2)
    (f : sectorSubmodule 32 odd) :
    (∫ x in ball (0 : ℝ^3) 32,
        ⟪publishedCompensation.cartesianOperator x (sectorValue odd f x), sectorValue odd f x⟫) -
      ∑ j, (∫ x in ball (0 : ℝ^3) 32, ⟪sectorValue odd f x,
        publishedCompensation.cartesianOperator x (ψbar j x)⟫) ^ 2 / μ j ≤
    ((Frozen.k5 : ℝ) + K₆ / (1 - ε₄ ^ 2)) * ‖sectorGradient odd f‖ ^ 2 +
      ((Frozen.eta2 : ℝ) * ((Frozen.k5 : ℝ) + K₆ / (1 - ε₄ ^ 2)) + ε₃ * p₀ / (1 - ε₃)) *
        ‖sectorValue odd f‖ ^ 2 := by
  have hη : (0 : ℝ) ≤ Frozen.eta2 := by norm_num [Frozen.eta2]
  have hδ : (0 : ℝ) ≤ Frozen.deltaQ := by norm_num [Frozen.deltaQ]
  have hk5 : (Frozen.k5 : ℝ) =
      (9 / 2 + Frozen.deltaQ) * ((Frozen.eta2 : ℝ) + (100 / 32) ^ 2)⁻¹ := by
    norm_num [Frozen.k5, Frozen.lambdaQ, Frozen.deltaQ, Frozen.eta2, Frozen.besselCut,
      Frozen.ballRadius]
  have hk50 : (0 : ℝ) ≤ Frozen.k5 := by rw [hk5]; positivity
  have htail : ∀ f, (∀ k, sectorEnergyForm 32 Frozen.eta2 odd f (ψ k) = 0) →
      (9 / 2 + Frozen.deltaQ) * ballMassForm odd f f ≤
        Frozen.k5 * sectorEnergyForm 32 Frozen.eta2 odd f f := by
    intro f hf
    rw [ballMassForm_self, hk5, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hT.tail f hf) (by positivity)
  have key := finiteRank_capture_le_of_shift_gram (sectorEnergyForm 32 Frozen.eta2 odd)
    (ballMassForm odd) (ballCompensationForm odd) (ballShiftedForm odd) (ballMassForm odd)
    (ballGradientForm odd) ψ C μ (η₂ := Frozen.eta2) (Λδ := 9 / 2 + Frozen.deltaQ)
    (K₅ := Frozen.k5) (K₆ := K₆) (ε₃ := ε₃) (ε₄ := ε₄) (δ := Frozen.deltaQ) (p₀ := p₀) hδ
    (fun f g ↦ by rw [ballShiftedForm_apply]; ring) ballMassForm_symm ballMassForm_nonneg
    (fun f ↦ sectorEnergyForm_eq _ f f) sectorEnergyForm_symm (sectorEnergyForm_nonneg hη)
    ballShiftedForm_symm ballShiftedForm_nonneg ballShiftedForm_le htail
    (hT.capture_bound C μ hK₆) (hT.angle_bound C μ (fun j ↦ (hμ j).ne') hε₄) hμ
    (hT.gram_lower C μ hε₃)
    (hT.sum_sq_div_le C μ ψbar hψbar hμ hμmax hμmax0 hp₀ hg hgram) hk50 hK₆0 hε₃0 hε₃1 hε₄1 f
  simp only [hT.ballCompensationForm_capturedMode C ψbar hψbar f, ballGradientForm_self,
    ballMassForm_self] at key
  rw [← ballCompensationForm_eq_integral]
  exact key

end NavierStokes.Nonuniqueness.Ball
