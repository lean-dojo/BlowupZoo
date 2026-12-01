/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Candidates.SobolevFields
public import Upstream.PDEAtlas.Fluid.NavierStokes.Selfsimilar.MassFieldFiniteRank

/-!
# The bounds (4.77), (4.79), (4.80), (4.83), (4.84) from Gram matrices

## Motivation

Five numbers of Section 4.5.1 of arXiv:2509.25116v3 (p. 43) bound the finite-rank map `G^U` of
the November data: `Θ_r^U`, `Θ_φ^U`, `Θ_∇φ^U`, `Θ_F^U` and `Θ_Q^U`. Each is a supremum over all
square integrable fields. To which finite statements about integrals of the stored fields do
they reduce?

## The idea

The map is `G^U f = ∑ⱼ ⟨f, qⱼ⟩ φⱼ` with `qⱼ = (λ̄ⱼ)⁻¹ Q ψ̄ⱼ`, and the other four expressions are
`∑ⱼ ⟨f, qⱼ⟩ Xⱼ` for another family: the columns of `∇φⱼ`, the forcing fields `Fⱼ`, the residuals.
Remark 8 of the paper (p. 33) bounds such a map by the Gram matrices of the two families: by the
largest eigenvalue of `C^{1/2} D C^{1/2}`, or by the trace of `C D`. So each printed bound follows
from enclosures of two Gram matrices of 18 fields and one inequality between 18 by 18 matrices.
The authors' code tests the spectral bound with upper matrices `U ⪰ C`, `V ⪰ D` and the
inequality `U V U ⪯ t U`, and the trace bound as the number `∑ᵢⱼ Cᵢⱼ Dᵢⱼ`. The theorems here take
these tests as hypotheses, in the form that a certificate proves.

## Main results

All for one example, the November data. Each takes finite matrix data as hypotheses and proves
the printed statement for every square integrable field.

* `even_coefficients_le_of_gram`: `EvenCoefficientsLe` from `∫ |∑ⱼ cⱼ qⱼ|² ≤ 5.25 |c|²` for all `c`.
* `even_coefficients_le_of_ldltCheck`: `EvenCoefficientsLe` from an enclosure of the Gram matrix of
  the fields `qⱼ^U` and a passing `LDLᵀ` check of `5.25 I` minus its centre.
* `even_amplification_le_of_upper`: `EvenAmplificationLe` from upper matrices of the Gram matrices
  of the `qⱼ` and of the `φⱼ` with `U V U ⪯ 4.29² U`.
* `even_grad_amplification_le_of_upper`: `EvenGradAmplificationLe`, the same with the Gram matrix of
  the gradients and `4.8²`.
* `even_forcing_le_of_trace`, `even_forcing_le_of_upper`: `EvenForcingLe` from `tr(C D) ≤ 0.0638²`,
  as the authors' code bounds it, or from upper matrices.
* `even_residual_le_of_trace`: `EvenResidualLe` from `tr(C D) ≤ (4.54·10⁻⁴)²` for the Gram matrix
  `D` of any fields that pair with the divergence-free fields of the even class as the residuals do.
* `memLp_two_fderiv_apply_phiEven`: the columns of `∇φⱼ` are square integrable.
* `integral_inner_qEven_eq`: the Gram entries of the `qⱼ` as integrals over the ball of any
  representatives of the retained eigenfunctions.

## Relations

The statements are those of `Candidates/FiniteRank.lean`. The general theorems are staged in
`Upstream/PDEAtlas/Fluid/NavierStokes/Selfsimilar/MassFieldFiniteRank.lean` (all finite families
of square integrable fields), and rest on `PDE.Analysis.norm_sum_inner_smul_sq_le_of_upper` and
`PDE.Analysis.norm_sum_inner_smul_sq_le` (Remark 8). The derivative of `G^U f` is
`November.fderiv_GEven`.

## What stays open

The hypotheses are not proved here: they are the certificates of the Gram matrices. For (4.84)
they follow from the node family of the even sector (`even_coefficients_le_of_total`,
`Forcing/EvenQEnclosure.lean`). In
`even_residual_le_of_trace` the fields `E j` are a hypothesis as well: the residual with its stored
pressure is the intended family, and `Candidates/ResidualPressure.lean` proves that it pairs as
the residual does (`even_residual_le_of_residualEvenP`).
-/

@[expose] public noncomputable section

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace PDE
open scoped ENNReal RealInnerProductSpace Matrix

namespace NavierStokes.Nonuniqueness.Exact.November

/-- The operator norm on `ℝ^3 →L[ℝ] ℝ^3`, named so that instance search finds it at once. -/
local instance finiteRankBoundsOpNormedAddCommGroup : NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ^3) :=
  inferInstance
/-- The real scalar action on `ℝ^3 →L[ℝ] ℝ^3`, for the operator norm. -/
local instance finiteRankBoundsOpNormedSpace : NormedSpace ℝ (ℝ^3 →L[ℝ] ℝ^3) := inferInstance

/-- **The Gram entries of the fields `qⱼ^U` are integrals over the ball.** For functions `ψa`,
`ψb` that agree almost everywhere on `Ω = B(0, 32)` with the retained eigenfunctions,
`∫ ⟨q_a, q_b⟩ = (λ̄_a λ̄_b)⁻¹ ∫_Ω ⟨Q ψa, Q ψb⟩`: the fields vanish outside `Ω` with `Q`. A
certificate evaluates the right side for smooth representatives. -/
theorem integral_inner_qEven_eq (a b : Fin 18) {ψa ψb : ℝ^3 → ℝ^3}
    (ha : psiEven a =ᵐ[volume.restrict (Metric.ball (0 : ℝ^3) 32)] ψa)
    (hb : psiEven b =ᵐ[volume.restrict (Metric.ball (0 : ℝ^3) 32)] ψb) :
    ∫ x, ⟪qEven a x, qEven b x⟫ =
      (evenEigenTable.eigenvalue a)⁻¹ * (evenEigenTable.eigenvalue b)⁻¹ *
        ∫ x in Metric.ball (0 : ℝ^3) 32, ⟪Q x (ψa x), Q x (ψb x)⟫ := by
  have hsupp : ∀ x, x ∉ Metric.ball (0 : ℝ^3) 32 → ⟪qEven a x, qEven b x⟫ = 0 := by
    intro x hx
    have h32 : 32 ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx
    simp [qEven, Q_eq_zero_of_le h32]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ha, hb] with x hxa hxb
  rw [qEven, qEven, hxa, hxb, real_inner_smul_left, real_inner_smul_right]
  ring

/-- **(4.84) from a Gram bound**: if `∫ |∑ⱼ cⱼ qⱼ|² ≤ 5.25 ∑ⱼ cⱼ²` for all `c`, that is if the
largest eigenvalue of the Gram matrix of the fields `qⱼ^U` is at most `5.25`, then
`Θ_Q^U ≤ 5.25`. -/
theorem even_coefficients_le_of_gram
    (h : ∀ c : Fin 18 → ℝ, ∫ x, ‖∑ j, c j • qEven j x‖ ^ 2 ≤ 525 / 100 * ∑ j, c j ^ 2) :
    EvenCoefficientsLe :=
  fun _ hf ↦ Selfsimilar.sum_sq_integral_inner_le_of_gram qEven memLp_two_qEven (by norm_num)
    h hf

/-- **(4.84) from an `LDLᵀ` factor at a centre.** If the entries of the Gram matrix of the
fields `qⱼ^U` are known up to `ε`, `|5.25 δᵢⱼ - ∫ ⟨qᵢ, qⱼ⟩ - Mᵢⱼ / 2 ^ s| ≤ ε` for an integer
matrix `M`, and the dense check `ldltCheck M L d s τ` passes with `18 ε ≤ τ`, then
`Θ_Q^U ≤ 5.25`. This is the test of the authors' code: a factor of `5.25 I` minus the computed
matrix, with the errors of the matrix charged to the smallest eigenvalue. -/
theorem even_coefficients_le_of_ldltCheck {M L : Fin 18 → Fin 18 → ℤ} {d : Fin 18 → ℕ} {s : ℕ}
    {τ : ℚ} (hldl : CAS.Numerics.ldltCheck M L d s τ = true) {ε : ℝ}
    (hG : ∀ i j : Fin 18, |(if i = j then (525 / 100 : ℝ) else 0) -
      (∫ x, ⟪qEven i x, qEven j x⟫) - (M i j : ℝ) / 2 ^ s| ≤ ε)
    (hε : 18 * ε ≤ τ) : EvenCoefficientsLe :=
  even_coefficients_le_of_gram fun c ↦ Selfsimilar.integral_norm_sq_sum_smul_le_of_ldltCheck qEven
    memLp_two_qEven hldl hG (by push_cast; exact hε) c

/-- **(4.79) from upper matrices** (Remark 8, as the authors' code tests it): let `U` be above
the Gram matrix of the fields `qⱼ^U` and `V` above that of the fields `φⱼ^U`, in the order of
quadratic forms, with `(U x)ᵀ V (U x) ≤ 4.29² xᵀ U x` for all `x` and `U` onto. Then
`Θ_φ^U ≤ 4.29`. -/
theorem even_amplification_le_of_upper {U V : Matrix (Fin 18) (Fin 18) ℝ}
    (hU : ∀ x : Fin 18 → ℝ, ∫ y, ‖∑ k, x k • qEven k y‖ ^ 2 ≤ x ⬝ᵥ U *ᵥ x)
    (hV : ∀ c : Fin 18 → ℝ, ∫ y, ‖∑ k, c k • phiEven k y‖ ^ 2 ≤ c ⬝ᵥ V *ᵥ c)
    (hcert : ∀ x : Fin 18 → ℝ, (U *ᵥ x) ⬝ᵥ V *ᵥ (U *ᵥ x) ≤ (429 / 100) ^ 2 * (x ⬝ᵥ U *ᵥ x))
    (hsurj : Function.Surjective U.mulVec) : EvenAmplificationLe :=
  fun _ hf ↦ Selfsimilar.integral_norm_sq_sum_coord_smul_le_of_upper qEven phiEven
    memLp_two_qEven memLp_two_phiEven (by positivity) hU hV hcert hsurj hf

/-- Every column of the gradient of an even inverse field is square integrable. -/
theorem memLp_two_fderiv_apply_phiEven (j : Fin 18) (v : ℝ^3) :
    MemLp (fun x ↦ fderiv ℝ (phiEven j) x v) 2 volume :=
  (ContinuousLinearMap.apply ℝ (ℝ^3) v).comp_memLp'
    (decayingFieldBounds_phiEven j).memLp_two_fderiv

/-- **(4.80) from upper matrices** (Remark 8): let `U` be above the Gram matrix of the fields
`qⱼ^U` and `V` above the Gram matrix of the gradients `∇φⱼ^U` (the sum over the three columns),
with `(U x)ᵀ V (U x) ≤ 4.8² xᵀ U x` for all `x` and `U` onto. Then `Θ_∇φ^U ≤ 4.8`. -/
theorem even_grad_amplification_le_of_upper {U V : Matrix (Fin 18) (Fin 18) ℝ}
    (hU : ∀ x : Fin 18 → ℝ, ∫ y, ‖∑ k, x k • qEven k y‖ ^ 2 ≤ x ⬝ᵥ U *ᵥ x)
    (hV : ∀ c : Fin 18 → ℝ, ∑ i : Fin 3,
      ∫ y, ‖∑ k, c k • fderiv ℝ (phiEven k) y (EuclideanSpace.single i 1)‖ ^ 2 ≤ c ⬝ᵥ V *ᵥ c)
    (hcert : ∀ x : Fin 18 → ℝ, (U *ᵥ x) ⬝ᵥ V *ᵥ (U *ᵥ x) ≤ (48 / 10) ^ 2 * (x ⬝ᵥ U *ᵥ x))
    (hsurj : Function.Surjective U.mulVec) : EvenGradAmplificationLe := by
  intro f hf
  have key := Selfsimilar.integral_sum_norm_sq_sum_coord_smul_le_of_upper qEven
    (fun j i x ↦ fderiv ℝ (phiEven j) x (EuclideanSpace.single i 1)) memLp_two_qEven
    (fun j i ↦ memLp_two_fderiv_apply_phiEven j _) (by positivity) hU hV hcert hsurj hf
  have hint (i : Fin 3) : Integrable fun x ↦
      ‖∑ j, coordEven f j • fderiv ℝ (phiEven j) x (EuclideanSpace.single i 1)‖ ^ 2 :=
    (memLp_finsetSum Finset.univ fun j _ ↦
      (memLp_two_fderiv_apply_phiEven j (EuclideanSpace.single i 1)).const_smul
        (coordEven f j)).norm.integrable_sq
  calc ∫ x, ∑ i : Fin 3, ‖fderiv ℝ (GEven f) x (EuclideanSpace.single i 1)‖ ^ 2
      = ∫ x, ∑ i : Fin 3,
          ‖∑ j, coordEven f j • fderiv ℝ (phiEven j) x (EuclideanSpace.single i 1)‖ ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [volume.ae_ne (0 : ℝ^3)] with x hx
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [fderiv_GEven f hx, sum_apply]
        rfl
    _ = ∑ i : Fin 3, ∫ x,
          ‖∑ j, coordEven f j • fderiv ℝ (phiEven j) x (EuclideanSpace.single i 1)‖ ^ 2 :=
        integral_finsetSum _ fun i _ ↦ hint i
    _ ≤ (48 / 10) ^ 2 * ∫ x, ‖f x‖ ^ 2 := key

/-- **(4.83) from the trace** (Remark 8, as the authors' code bounds it): if
`∑ᵢⱼ ⟨qᵢ, qⱼ⟩ ⟨Fᵢ, Fⱼ⟩ ≤ 0.0638²` for the fields `qⱼ^U` and `Fⱼ^U`, then `Θ_F^U ≤ 0.0638`. The
sum is the trace of the product of the two Gram matrices. -/
theorem even_forcing_le_of_trace
    (h : ∑ i, ∑ j, (∫ y, ⟪qEven i y, qEven j y⟫) * ∫ y, ⟪forcingEven i y, forcingEven j y⟫ ≤
      (638 / 10 ^ 4) ^ 2) : EvenForcingLe := by
  intro f hf
  exact (Selfsimilar.integral_norm_sq_sum_coord_smul_le_trace qEven forcingEven memLp_two_qEven
    memLp_two_forcingEven hf).trans
      (mul_le_mul_of_nonneg_right h (integral_nonneg fun x ↦ sq_nonneg _))

/-- **(4.83) from upper matrices** (Remark 8): let `U` be above the Gram matrix of the fields
`qⱼ^U` and `V` above that of the fields `Fⱼ^U`, with `(U x)ᵀ V (U x) ≤ 0.0638² xᵀ U x` for all
`x` and `U` onto. Then `Θ_F^U ≤ 0.0638`. -/
theorem even_forcing_le_of_upper {U V : Matrix (Fin 18) (Fin 18) ℝ}
    (hU : ∀ x : Fin 18 → ℝ, ∫ y, ‖∑ k, x k • qEven k y‖ ^ 2 ≤ x ⬝ᵥ U *ᵥ x)
    (hV : ∀ c : Fin 18 → ℝ, ∫ y, ‖∑ k, c k • forcingEven k y‖ ^ 2 ≤ c ⬝ᵥ V *ᵥ c)
    (hcert : ∀ x : Fin 18 → ℝ,
      (U *ᵥ x) ⬝ᵥ V *ᵥ (U *ᵥ x) ≤ (638 / 10 ^ 4) ^ 2 * (x ⬝ᵥ U *ᵥ x))
    (hsurj : Function.Surjective U.mulVec) : EvenForcingLe :=
  fun _ hf ↦ Selfsimilar.integral_norm_sq_sum_coord_smul_le_of_upper qEven forcingEven
    memLp_two_qEven memLp_two_forcingEven (by positivity) hU hV hcert hsurj hf

/-- **(4.77) from the trace** (Remark 8, as the authors' code bounds it). Let `E j` be square
integrable fields that pair with every divergence-free field of the even class as the fields
`residualEven j` do. If `∑ᵢⱼ ⟨qᵢ, qⱼ⟩ ⟨Eᵢ, Eⱼ⟩ ≤ (4.54·10⁻⁴)²`, then `Θ_r^U ≤ 4.54·10⁻⁴`. The
intended `E j` is the residual of the solve (4.13) with its stored pressure. -/
theorem even_residual_le_of_trace (E : Fin 18 → ℝ^3 → ℝ^3) (hE : ∀ j, MemLp (E j) 2 volume)
    (hpair : ∀ (j : Fin 18) (f : ℝ^3 → ℝ^3), MemLp f 2 volume →
      IncompressibleFlow.DistributionallyDivergenceFree f → IsEvenAxisymmetric f →
        ∫ x, ⟪residualEven j x, f x⟫ = ∫ x, ⟪E j x, f x⟫)
    (h : ∑ i, ∑ j, (∫ y, ⟪qEven i y, qEven j y⟫) * ∫ y, ⟪E i y, E j y⟫ ≤
      (454 / 10 ^ 6) ^ 2) : EvenResidualLe := by
  intro f hf hdiv heven
  have hp (j : Fin 18) : ∫ x, ⟪residualEven j x, f x⟫ = ∫ x, ⟪E j x, f x⟫ :=
    hpair j f hf hdiv heven
  simp only [hp]
  refine Selfsimilar.abs_sum_coord_mul_integral_inner_le E hE (coordEven f) (by norm_num) hf ?_
  exact (Selfsimilar.integral_norm_sq_sum_coord_smul_le_trace qEven E memLp_two_qEven hE hf).trans
    (mul_le_mul_of_nonneg_right h (integral_nonneg fun x ↦ sq_nonneg _))

end NavierStokes.Nonuniqueness.Exact.November
