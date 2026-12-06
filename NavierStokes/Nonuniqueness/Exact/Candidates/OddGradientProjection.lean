/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Candidates.OddGram
public import NavierStokes.Nonuniqueness.Exact.Trial.MassFinal
public import Upstream.PDEAtlas.Analysis.MeasureTheory.Lp.YoungCorrection

/-!
# The late projection of the gradient Gram matrix by Young's inequality

## Motivation

(4.82) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) needs, through Remark 8
(p. 33), a matrix above the Gram matrix `D⊥` of the gradients of the projected fields
`φ_j = -(Φ_j - b_j v̄)`. A kernel program bounds the form of the Gram matrix `D_φ` of the
gradients of the raw fields `Φ_j` from above. Which matrix above `D⊥` does an upper matrix of
`D_φ` give, if only the masses `b_j = ⟨Φ_j, v̄⟩` and the number `d₀ = ‖∇v̄‖²` are bounded?

## The idea

The form of `D⊥` at `c` is `∫ ∑_k |∂_k (∑_j c_j φ_j)|²`. Away from the origin, which is almost
everywhere, `∑_j c_j ∂_k φ_j = -(X_k - t ∂_k v̄)` with `X_k = ∑_j c_j ∂_k Φ_j` and `t = b·c`.
For every `η > 0`, `|X_k - t ∂_k v̄|² ≤ (1+η) |X_k|² + (1+1/η) t² |∂_k v̄|²`. The integral of the
sum over `k` of the right side is `(1+η) cᵀ D_φ c + (1+1/η) t² d₀`, and `t² ≤ |b|² |c|²` by the
Cauchy-Schwarz inequality. So `D⊥ ⪯ (1+η) D_φ + (1+1/η) d₀ |b|²` in the order of quadratic
forms. The cross numbers `d_j = ⟨∇Φ_j, ∇v̄⟩` do not enter. The inequality of the integrals is
a general statement about a row of functions corrected by a multiple of a second row; here the
rows are the three columns `X_k` and `∂_k v̄`.

## Main results

All for one example, the November data, and for every `η > 0` and every `c`.

* `sum_smul_fderiv_phiOdd_apply` (every `x ≠ 0`, every direction): the combination of the
  derivatives of the fields `φ_j` is minus the combination of the derivatives of the raw
  fields, corrected by `(∑_j c_j b_j) ∇v̄`.
* `integrable_norm_sq_sum_smul_fderiv_rawInverseOdd`, `integrable_norm_sq_fderiv_vbar`,
  `integral_sum_norm_sq_sum_smul_fderiv_rawInverseOdd`, `gradVbarSq_nonneg`: the squares are
  integrable, the form of `D_φ` is `∫ ∑_k |∑_j c_j ∂_k Φ_j|²`, and `d₀ ≥ 0`.
* `dotProduct_gramGradOdd_mulVec_le_young`:
  `cᵀ D⊥ c ≤ (1+η) cᵀ D_φ c + (1+1/η) d₀ (∑_j b_j²) |c|²`, a case of the general inequality
  for a corrected row, followed by the Cauchy-Schwarz inequality for `t²`.
* `dotProduct_gramGradOdd_mulVec_le_of_raw` (every matrix `V` above `D_φ`, every bound `β` of
  the numbers `|b_j|` and every bound `γ` of `d₀`): `D⊥ ⪯ (1+η) V + (1+1/η) γ · 25 β²`.

## Relations

Uses `fderiv_phiOdd_apply`, `integrable_norm_sq_sum_smul_fderiv_phiOdd`,
`sum_integral_norm_sq_sum_smul_fderiv_phiOdd`, `decayingFieldBounds_rawInverseOdd`,
`SpectralProfile.DecayingFieldBounds.memLp_two_fderiv_apply` (`Candidates/OddGram.lean`),
`decayingFieldBounds_vbar` (`Candidates/Normalization.lean`),
`PDE.Analysis.integral_sum_norm_sq_sum_smul`
(`Upstream/PDEAtlas/Analysis/MeasureTheory/Lp/InnerCombination.lean`),
`PDE.Analysis.integral_sum_norm_sq_le_young_of_norm_le_sub_smul`
(`Upstream/PDEAtlas/Analysis/MeasureTheory/Lp/YoungCorrection.lean`), the inequality for a row
of functions on a measure space corrected by a multiple of a second row, of which
`dotProduct_gramGradOdd_mulVec_le_young` is a case, Mathlib's
`Finset.sum_mul_sq_le_sq_mul_sq`, the even family's
`FiniteRank.dotProduct_smul_add_diagonal_mulVec` and `FiniteRank.sum_fin_const_le`
(`Exact/Trial/MassFinal.lean`) and SymLean's
`CAS.Analysis.Matrix.sum_sum_mul_mul_eq_dotProduct_mulVec`. The result is a hypothesis `hV` of
`odd_grad_amplification_le_of_upper` (`Candidates/OddGram.lean`). The authors' test keeps the factor
`1` in front of `D_φ` in the identity `D⊥ = D_φ - b dᵀ - d bᵀ + d₀ b bᵀ`
(`integral_sum_inner_fderiv_phiOdd`, `Candidates/OddGram.lean`) and needs bounds of the numbers
`d_j` as well; no upper matrix of `D⊥` in that form is stated in this library.

## What stays open

The upper matrix `V` of `D_φ` and the bounds of `b_j` and `d₀` are hypotheses here. All three
are theorems for the November data: the matrix in `ExactCert/OddFields/GradientFinal.lean`,
`|b_j| ≤ 1.9·10⁻⁵`, which gives the `1/100` of the test, in
`ExactCert/OddFields/CrossFinal.lean` (`OddFields.abs_massPhiVbar_le`) and `d₀ ≤ 2` in
`ExactCert/OddMatrix/GradientTest.lean` (`OddMatrix.gradVbarSq_le_two`), where (4.82) follows
with no hypothesis (`OddMatrix.grad_amplification_le`). No two-sided enclosure of an entry of `D_φ`
is proved. The two statements `dotProduct_gramGradOdd_mulVec_le_young` and
`dotProduct_gramGradOdd_mulVec_le_of_raw` are for the 25 November fields. The form for one
correction field, a row `A_k - t B_k` of functions on a measure space with integrable squared
norms, is `PDE.Analysis.integral_sum_norm_sq_le_young_of_norm_le_sub_smul`. The family form
with a matrix, for every finite family `ψ_j - b_j v` with square integrable columns of the
derivatives, is stated for the 25 fields only.
-/

@[expose] public noncomputable section

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace PDE
open NavierStokes.Nonuniqueness.FiniteRank (dotProduct_smul_add_diagonal_mulVec sum_fin_const_le)
open scoped ENNReal RealInnerProductSpace Matrix

namespace NavierStokes.Nonuniqueness.Exact.November

/-! ### The combination of the derivatives -/

/-- **The combination of the derivatives of the projected fields away from the origin.** For
every `c`, every `x ≠ 0` and every direction `e`,
`∑_j c_j ∇φ_j(x) e = -(∑_j c_j ∇Φ_j(x) e - (∑_j c_j b_j) ∇v̄(x) e)`. It is
`fderiv_phiOdd_apply` in every term. -/
theorem sum_smul_fderiv_phiOdd_apply (c : Fin 25 → ℝ) {x : ℝ^3} (hx : x ≠ 0) (e : ℝ^3) :
    ∑ j, c j • fderiv ℝ (phiOdd j) x e =
      -(∑ j, c j • fderiv ℝ (rawInverseOdd j).cartesianVelocity x e -
        (∑ j, c j * massPhiVbar j) • fderiv ℝ vbar x e) := by
  have h1 : ∀ j : Fin 25, c j • fderiv ℝ (phiOdd j) x e =
      -(c j • fderiv ℝ (rawInverseOdd j).cartesianVelocity x e -
        (c j * massPhiVbar j) • fderiv ℝ vbar x e) := fun j ↦ by
    rw [fderiv_phiOdd_apply j hx, smul_neg, smul_sub, smul_smul]
  rw [Finset.sum_congr rfl fun j _ ↦ h1 j, Finset.sum_neg_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_smul]

/-! ### Integrability, and the form of the raw matrix -/

/-- A combination of one column of the gradients `∇Φⱼ` of the raw odd inverse fields has an
integrable square, for every `c` and every column. -/
theorem integrable_norm_sq_sum_smul_fderiv_rawInverseOdd (c : Fin 25 → ℝ) (i : Fin 3) :
    Integrable fun x ↦
      ‖∑ j, c j •
        fderiv ℝ (rawInverseOdd j).cartesianVelocity x (EuclideanSpace.single i 1)‖ ^ 2 :=
  (memLp_finsetSum Finset.univ fun j _ ↦
    ((decayingFieldBounds_rawInverseOdd j).memLp_two_fderiv_apply
      (EuclideanSpace.single i (1 : ℝ))).const_smul (c j)).norm.integrable_sq

/-- Every column of the gradient of `v̄` has an integrable square. -/
theorem integrable_norm_sq_fderiv_vbar (i : Fin 3) :
    Integrable fun x ↦ ‖fderiv ℝ vbar x (EuclideanSpace.single i 1)‖ ^ 2 :=
  (decayingFieldBounds_vbar.memLp_two_fderiv_apply
    (EuclideanSpace.single i (1 : ℝ))).norm.integrable_sq

/-- The form of `D_φ` is the squared norm of the combination of the gradients of the raw
fields, with the three columns added: `∫ ∑ᵢ |∑ⱼ cⱼ ∂ᵢΦⱼ|² = cᵀ D_φ c`, for every `c`. It is
`PDE.Analysis.integral_sum_norm_sq_sum_smul`. -/
theorem integral_sum_norm_sq_sum_smul_fderiv_rawInverseOdd (c : Fin 25 → ℝ) :
    ∫ x, ∑ i : Fin 3, ‖∑ j, c j •
        fderiv ℝ (rawInverseOdd j).cartesianVelocity x (EuclideanSpace.single i 1)‖ ^ 2 =
      c ⬝ᵥ gramGradRawOdd *ᵥ c :=
  PDE.Analysis.integral_sum_norm_sq_sum_smul
    (ψ := fun j i x ↦
      fderiv ℝ (rawInverseOdd j).cartesianVelocity x (EuclideanSpace.single i 1))
    (fun j _ ↦ (decayingFieldBounds_rawInverseOdd j).memLp_two_fderiv_apply _)
    (D := gramGradRawOdd) (fun _ _ ↦ rfl) c

/-- The number `d₀ = ∫ ∑_k |∂_k v̄|²` is nonnegative: it is an integral of squares. -/
theorem gradVbarSq_nonneg : 0 ≤ gradVbarSq :=
  integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-! ### Young's inequality for the forms -/

/-- **The late projection of the gradient form by Young's inequality.** For every `η > 0` and
every `c`, `cᵀ D⊥ c ≤ (1+η) cᵀ D_φ c + (1+1/η) d₀ (∑_j b_j²) (∑_j c_j²)`, with `D⊥ = gramGradOdd`,
`D_φ = gramGradRawOdd`, `b = massPhiVbar` and `d₀ = gradVbarSq`. The form of `D⊥` is the
integral of `∑_k |∑_j c_j ∂_k φ_j|²`. The inequality of the integrals is
`PDE.Analysis.integral_sum_norm_sq_le_young_of_norm_le_sub_smul` for the rows
`X_k = ∑_j c_j ∂_k Φ_j` and `∂_k v̄` with `t = ∑_j c_j b_j`: away from the origin
`|∑_j c_j ∂_k φ_j| = |X_k - t ∂_k v̄|` (`sum_smul_fderiv_phiOdd_apply`). Then
`(∑_j c_j b_j)² ≤ (∑_j b_j²) (∑_j c_j²)`. -/
theorem dotProduct_gramGradOdd_mulVec_le_young {η : ℝ} (hη : 0 < η) (c : Fin 25 → ℝ) :
    c ⬝ᵥ gramGradOdd *ᵥ c ≤
      (1 + η) * (c ⬝ᵥ gramGradRawOdd *ᵥ c) +
        (1 + 1 / η) * (gradVbarSq * ((∑ j, massPhiVbar j ^ 2) * ∑ j, c j ^ 2)) := by
  have hyoung : ∫ x, ∑ k : Fin 3,
      ‖∑ j, c j • fderiv ℝ (phiOdd j) x (EuclideanSpace.single k 1)‖ ^ 2 ≤
      (1 + η) * (∫ x, ∑ k : Fin 3, ‖∑ j, c j •
          fderiv ℝ (rawInverseOdd j).cartesianVelocity x (EuclideanSpace.single k 1)‖ ^ 2) +
        (1 + 1 / η) * ((∑ j, c j * massPhiVbar j) ^ 2 *
          ∫ x, ∑ k : Fin 3, ‖fderiv ℝ vbar x (EuclideanSpace.single k 1)‖ ^ 2) :=
    PDE.Analysis.integral_sum_norm_sq_le_young_of_norm_le_sub_smul hη
      (fun k ↦ integrable_norm_sq_sum_smul_fderiv_rawInverseOdd c k)
      (fun k ↦ integrable_norm_sq_fderiv_vbar k)
      (by
        filter_upwards [volume.ae_ne (0 : ℝ^3)] with x hx k
        rw [sum_smul_fderiv_phiOdd_apply c hx]
        exact (norm_neg _).le)
  have hφD : ∫ x, ∑ k : Fin 3,
      ‖∑ j, c j • fderiv ℝ (phiOdd j) x (EuclideanSpace.single k 1)‖ ^ 2 =
      c ⬝ᵥ gramGradOdd *ᵥ c :=
    (integral_finsetSum Finset.univ fun k _ ↦
      integrable_norm_sq_sum_smul_fderiv_phiOdd c k).trans
      (sum_integral_norm_sq_sum_smul_fderiv_phiOdd c)
  have hd : ∫ x, ∑ k : Fin 3, ‖fderiv ℝ vbar x (EuclideanSpace.single k 1)‖ ^ 2 =
      gradVbarSq := rfl
  have hCS : (∑ j, c j * massPhiVbar j) ^ 2 ≤ (∑ j, massPhiVbar j ^ 2) * ∑ j, c j ^ 2 :=
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c massPhiVbar).trans_eq (mul_comm _ _)
  have hη2 : 0 ≤ 1 + 1 / η := by positivity
  rw [hφD, integral_sum_norm_sq_sum_smul_fderiv_rawInverseOdd c, hd] at hyoung
  refine hyoung.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hη2))
  exact (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left hCS gradVbarSq_nonneg)

/-- **An upper matrix of `D⊥` from an upper matrix of `D_φ`.** Let `V` be above the Gram matrix
`D_φ = gramGradRawOdd` of the gradients of the raw fields in the order of quadratic forms, let
`|massPhiVbar j| ≤ β` for the 25 masses, and let `gradVbarSq ≤ γ`. Then for every `η > 0` the
matrix `(1+η) V + (1+1/η) γ · 25 β² I` is above `D⊥ = gramGradOdd`:
`cᵀ D⊥ c ≤ cᵀ ((1+η) V + (1+1/η) γ · 25 β² I) c` for every `c`. This is the hypothesis `hV` of
`odd_grad_amplification_le_of_upper`. The proof is `dotProduct_gramGradOdd_mulVec_le_young` with
`∑_j massPhiVbar j ² ≤ 25 β²` and `0 ≤ gradVbarSq ≤ γ`. -/
theorem dotProduct_gramGradOdd_mulVec_le_of_raw {V : Matrix (Fin 25) (Fin 25) ℝ}
    (hV : ∀ c : Fin 25 → ℝ, c ⬝ᵥ gramGradRawOdd *ᵥ c ≤ c ⬝ᵥ V *ᵥ c) {β γ η : ℝ} (hη : 0 < η)
    (hb : ∀ i, |massPhiVbar i| ≤ β) (hd : gradVbarSq ≤ γ) (c : Fin 25 → ℝ) :
    c ⬝ᵥ gramGradOdd *ᵥ c ≤
      c ⬝ᵥ ((1 + η) • V + Matrix.diagonal fun _ ↦ (1 + 1 / η) * (γ * (25 * β ^ 2))) *ᵥ c := by
  have hS : (0 : ℝ) ≤ ∑ j, c j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hSb0 : (0 : ℝ) ≤ ∑ j, massPhiVbar j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hSb : ∑ j, massPhiVbar j ^ 2 ≤ 25 * β ^ 2 :=
    (Finset.sum_le_sum fun j _ ↦ sq_le_sq' (abs_le.mp (hb j)).1 (abs_le.mp (hb j)).2).trans
      (sum_fin_const_le (by norm_num) le_rfl)
  have hη1 : 0 ≤ 1 + η := by linarith
  have hη2 : 0 ≤ 1 + 1 / η := by positivity
  have h2 : gradVbarSq * ((∑ j, massPhiVbar j ^ 2) * ∑ j, c j ^ 2) ≤
      γ * (25 * β ^ 2 * ∑ j, c j ^ 2) :=
    mul_le_mul hd (mul_le_mul_of_nonneg_right hSb hS) (mul_nonneg hSb0 hS)
      (gradVbarSq_nonneg.trans hd)
  have hform : c ⬝ᵥ ((1 + η) • V +
      Matrix.diagonal fun _ ↦ (1 + 1 / η) * (γ * (25 * β ^ 2))) *ᵥ c =
      (1 + η) * (c ⬝ᵥ V *ᵥ c) + (1 + 1 / η) * (γ * (25 * β ^ 2)) * ∑ j, c j ^ 2 :=
    (dotProduct_smul_add_diagonal_mulVec V (1 + η) _ c).trans
      (by rw [CAS.Analysis.Matrix.sum_sum_mul_mul_eq_dotProduct_mulVec])
  rw [hform]
  exact ((dotProduct_gramGradOdd_mulVec_le_young hη c).trans
    (add_le_add (mul_le_mul_of_nonneg_left (hV c) hη1)
      (mul_le_mul_of_nonneg_left h2 hη2))).trans_eq (by ring)

end NavierStokes.Nonuniqueness.Exact.November
