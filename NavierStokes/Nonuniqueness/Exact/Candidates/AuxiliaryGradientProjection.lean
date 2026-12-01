/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Candidates.AuxiliaryBound
public import NavierStokes.Nonuniqueness.Exact.Candidates.OddGradientProjection

/-!
# The gradient of the projected trial of (4.87) by Young's inequality

## Motivation

(4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) needs a bound of
`‖∇w⊥‖²` for the projected trial `w⊥ = w̄ - γ v̄`, `γ = ⟨w̄, v̄⟩`, of Step 7 of the authors'
computation. Which bound of it follows from a bound of `‖∇w̄‖²` for the stored trial `w̄`, a
bound of `|γ|` and a bound of `d₀ = ‖∇v̄‖²`?

## The idea

Here `‖∇u‖²` is the integral of `∑_k |∂_k u|²` over `ℝ³`, with the three columns `∂_k u` of
the derivative. Away from the origin, which is almost everywhere, `w̄` and `v̄` are
differentiable and `∂_k w⊥ = ∂_k w̄ - γ ∂_k v̄`. For every `η > 0`,
`|∂_k w̄ - γ ∂_k v̄|² ≤ (1+η) |∂_k w̄|² + (1+1/η) γ² |∂_k v̄|²`. The integral of the sum over `k`
gives `‖∇w⊥‖² ≤ (1+η) ‖∇w̄‖² + (1+1/η) γ² d₀`. The pairing `⟨∇w̄, ∇v̄⟩` does not enter. The
right side grows with `‖∇w̄‖²`, `|γ|` and `d₀`, so bounds `G`, `g` and `d` of these three
numbers give `‖∇w⊥‖² ≤ (1+η) G + (1+1/η) g² d`. The inequality of the integrals is a general
statement about a row of functions corrected by a multiple of a second row. (4.82) uses it
for a combination of 25 fields. Here the rows are the columns of the gradients of `w̄` and
of `v̄`.

## Main results

* `SpectralProfile.DecayingFieldBounds.integrable_norm_sq_fderiv_apply` (scope: all decaying
  fields `u` of level 8, every vector `e`): `|∇u e|²` is integrable on `ℝ³`.
* `fderiv_auxiliaryPerp_apply` (one example, the November data; every `x ≠ 0`, every vector
  `e`): `∇w⊥(x) e = ∇w̄(x) e - γ ∇v̄(x) e`.
* `integral_sum_norm_sq_fderiv_auxiliaryPerp_le_young` (one example, the November data; every
  `η > 0`): `‖∇w⊥‖² ≤ (1+η) ‖∇w̄‖² + (1+1/η) γ² d₀`.
* `integral_sum_norm_sq_fderiv_auxiliaryPerp_le_of_raw` (one example, the November data; every
  `η > 0`, every bound `G` of `‖∇w̄‖²`, `g` of `|γ|` and `d` of `d₀`):
  `‖∇w⊥‖² ≤ (1+η) G + (1+1/η) g² d`.

## Relations

Uses `auxiliaryPerp`, `rawAuxiliary`, `rawAuxiliary_scale_pos` (`Candidates/AuxiliaryBound.lean`),
`Eigenpair.CandidateCoefficients.decayingFieldBounds` (`Candidates/EigenpairRegularity.lean`),
`decayingFieldBounds_vbar` (`Candidates/Normalization.lean`),
`SpectralProfile.DecayingFieldBounds.memLp_two_fderiv_apply`, `gradVbarSq`
(`Candidates/OddGram.lean`), `integrable_norm_sq_fderiv_vbar`, `gradVbarSq_nonneg`
(`Candidates/OddGradientProjection.lean`) and
`PDE.Analysis.integral_sum_norm_sq_le_young_of_norm_le_sub_smul`
(`Upstream/PDEAtlas/Analysis/MeasureTheory/Lp/YoungCorrection.lean`), the inequality for a row
of functions on a measure space corrected by a multiple of a second row, of which
`integral_sum_norm_sq_fderiv_auxiliaryPerp_le_young` is a case.
`dotProduct_gramGradOdd_mulVec_le_young` (`Candidates/OddGradientProjection.lean`) is the case
of a combination of the 25 odd inverse fields, and `fderiv_phiOdd_apply`
(`Candidates/OddGram.lean`) is the twin of `fderiv_auxiliaryPerp_apply` for these fields.
`integrable_norm_sq_fderiv_vbar` is the case of `v̄` and a basis vector of
`DecayingFieldBounds.integrable_norm_sq_fderiv_apply`; an `example` proves this link.

`OddMatrix.integral_sum_norm_sq_fderiv_auxiliaryPerp_le`
(`ExactCert/OddMatrix/Enclosures.lean`) uses the second bound with `η = 1/500`, the proved
bound of `‖∇w̄‖²` (`OddFields.integral_sum_norm_sq_fderiv_rawAuxiliary_le`,
`ExactCert/OddFields/AuxiliaryGradientFinal.lean`), `g = 1/200` from the proved bound of the
pairing (`OddFields.abs_integral_inner_rawAuxiliary_vbar_le`,
`ExactCert/OddFields/AuxiliaryMassFinal.lean`) and `d = 2`. The left side of the two
bounds is the left side of the hypothesis `hw₁` of `eigenvalue_functional_le_of_bounds` and of
`eigenvalue_functional_le_of_coeff` (`Candidates/AuxiliaryBound.lean`);
`OddMatrix.AuxiliaryEnclosures.eigenvalue_functional_le` (`ExactCert/OddMatrix/Enclosures.lean`)
uses the second with the bound `894/10`. It is the squared
norm of the gradient of `w⊥` as an element of
`H¹(ℝ³)³` (`norm_gradientCLM_auxiliaryPerpH1_sq`, `Candidates/AuxiliaryBound.lean`).

## What stays open

The bound `G` of `‖∇w̄‖²` and the bound `g` of `|γ|` are hypotheses here. Both are theorems of
`ExactCert/OddFields/`: `‖∇w̄‖² ≤ 89.16` (`AuxiliaryGradientFinal.lean`) and `|γ| ≤ 7.4·10⁻⁵`
(`AuxiliaryMassFinal.lean`). The bound of `d₀` is a theorem too, `d₀ ≤ 2`
(`OddMatrix.gradVbarSq_le_two`, `ExactCert/OddMatrix/GradientTest.lean`). So `‖∇w⊥‖² ≤ 89.4`
is a theorem with no hypothesis, `OddMatrix.integral_sum_norm_sq_fderiv_auxiliaryPerp_le`
(`ExactCert/OddMatrix/Enclosures.lean`). (4.87) follows from it and the two families of
`OddMatrix.AuxiliaryEnclosures`: `OddMatrix.eigenvalue_functional_le`
(`ExactCert/OddMatrix/OddFamilyBounds.lean`). For
positive `G`, `g`, `d` the best `η` is `g √d / √G`, where the right side is `(√G + g √d)²`;
the form with the square roots is not stated. The float value of `‖∇w⊥‖²` is `89.0710`
(`ExactCert/OddMatrix/Enclosures.lean`).

The authors' computation encloses `-⟨w⊥, Δw⊥⟩` (`norm_gradientCLM_auxiliaryPerpH1_sq_eq_neg`,
`Candidates/AuxiliaryBound.lean`). That route is not used here, and neither is the identity
`‖∇w⊥‖² = ‖∇w̄‖² - 2γ ⟨∇w̄, ∇v̄⟩ + γ² d₀`, which needs the pairing of the two gradients. The
two bounds are stated for the trial of the November data. The same two statements for any two
decaying fields `u`, `v` and any number `t` in the place of `w̄`, `v̄`, `γ` are not stated.
-/

@[expose] public noncomputable section

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace PDE
open scoped ENNReal RealInnerProductSpace

namespace NavierStokes.Nonuniqueness.Exact.November

/-! ### Integrability, and the derivative of the projected trial -/

/-- **A derivative of a decaying field in one direction has an integrable square.** For every
decaying field `u` of level 8 and every vector `e`, the function `x ↦ |∇u(x) e|²` is integrable
on `ℝ³`. The function `x ↦ ∇u(x) e` is square integrable
(`DecayingFieldBounds.memLp_two_fderiv_apply`). -/
theorem _root_.NavierStokes.SpectralProfile.DecayingFieldBounds.integrable_norm_sq_fderiv_apply
    {u : ℝ^3 → ℝ^3} (hu : SpectralProfile.DecayingFieldBounds u) (e : ℝ^3) :
    Integrable fun x ↦ ‖fderiv ℝ u x e‖ ^ 2 :=
  (hu.memLp_two_fderiv_apply e).norm.integrable_sq

/-- The statement for the columns of the gradient of `v̄` (`integrable_norm_sq_fderiv_vbar`,
`Candidates/OddGradientProjection.lean`) is the case of `v̄` and a basis vector. -/
example : type_of% @integrable_norm_sq_fderiv_vbar := fun i ↦
  decayingFieldBounds_vbar.integrable_norm_sq_fderiv_apply (EuclideanSpace.single i (1 : ℝ))

/-- **The derivative of the projected trial away from the origin.** For every `x ≠ 0` and
every vector `e`, `∇w⊥(x) e = ∇w̄(x) e - γ ∇v̄(x) e`, with `w⊥ = auxiliaryPerp`, `w̄` the stored
trial `rawAuxiliary` and `γ = ⟨w̄, v̄⟩`. Both `w̄` and `v̄` are differentiable at `x`, so the
derivative of `w̄ - γ v̄` is the combination of the two derivatives. -/
theorem fderiv_auxiliaryPerp_apply {x : ℝ^3} (hx : x ≠ 0) (e : ℝ^3) :
    fderiv ℝ auxiliaryPerp x e =
      fderiv ℝ rawAuxiliary.cartesianVelocity x e -
        (∫ y, ⟪rawAuxiliary.cartesianVelocity y, vbar y⟫) • fderiv ℝ vbar x e := by
  have hw := rawAuxiliary.decayingFieldBounds rawAuxiliary_scale_pos
  have hdw := (hw.contDiffAt hx).differentiableAt (by norm_num)
  have hdv := (decayingFieldBounds_vbar.contDiffAt hx).differentiableAt (by norm_num)
  have h : HasFDerivAt auxiliaryPerp
      (fderiv ℝ rawAuxiliary.cartesianVelocity x -
        (∫ y, ⟪rawAuxiliary.cartesianVelocity y, vbar y⟫) • fderiv ℝ vbar x) x :=
    hdw.hasFDerivAt.sub
      (hdv.hasFDerivAt.const_smul (∫ y, ⟪rawAuxiliary.cartesianVelocity y, vbar y⟫))
  exact congrArg (fun A : ℝ^3 →L[ℝ] ℝ^3 ↦ A e) h.fderiv

/-! ### Young's inequality for the gradient of the projected trial -/

/-- **The gradient of the projected trial by Young's inequality.** For every `η > 0`,
`‖∇w⊥‖² ≤ (1+η) ‖∇w̄‖² + (1+1/η) γ² d₀`, with `w⊥ = auxiliaryPerp`, `w̄` the stored trial
`rawAuxiliary`, `γ = ⟨w̄, v̄⟩` and `d₀ = gradVbarSq`. Each squared norm is the integral of
`∑_k |∂_k u|²` over `ℝ³`. So bounds of the gradient of the stored trial, of `γ` and of `d₀`
bound the gradient of the projected trial, which (4.87) needs; the pairing `⟨∇w̄, ∇v̄⟩` does
not enter. The inequality is `PDE.Analysis.integral_sum_norm_sq_le_young_of_norm_le_sub_smul`
for the rows `∂_k w̄` and `∂_k v̄` with `t = γ`: away from the origin
`∂_k w⊥ = ∂_k w̄ - γ ∂_k v̄` (`fderiv_auxiliaryPerp_apply`). -/
theorem integral_sum_norm_sq_fderiv_auxiliaryPerp_le_young {η : ℝ} (hη : 0 < η) :
    ∫ x, ∑ i : Fin 3, ‖fderiv ℝ auxiliaryPerp x (EuclideanSpace.single i 1)‖ ^ 2 ≤
      (1 + η) * (∫ x, ∑ i : Fin 3,
          ‖fderiv ℝ rawAuxiliary.cartesianVelocity x (EuclideanSpace.single i 1)‖ ^ 2) +
        (1 + 1 / η) * ((∫ y, ⟪rawAuxiliary.cartesianVelocity y, vbar y⟫) ^ 2 * gradVbarSq) := by
  have hyoung : ∫ x, ∑ k : Fin 3,
      ‖fderiv ℝ auxiliaryPerp x (EuclideanSpace.single k 1)‖ ^ 2 ≤
      (1 + η) * (∫ x, ∑ k : Fin 3,
          ‖fderiv ℝ rawAuxiliary.cartesianVelocity x (EuclideanSpace.single k 1)‖ ^ 2) +
        (1 + 1 / η) * ((∫ y, ⟪rawAuxiliary.cartesianVelocity y, vbar y⟫) ^ 2 *
          ∫ x, ∑ k : Fin 3, ‖fderiv ℝ vbar x (EuclideanSpace.single k 1)‖ ^ 2) :=
    PDE.Analysis.integral_sum_norm_sq_le_young_of_norm_le_sub_smul hη
      (fun k ↦ (rawAuxiliary.decayingFieldBounds
        rawAuxiliary_scale_pos).integrable_norm_sq_fderiv_apply
          (EuclideanSpace.single k (1 : ℝ)))
      (fun k ↦ integrable_norm_sq_fderiv_vbar k)
      (by
        filter_upwards [volume.ae_ne (0 : ℝ^3)] with x hx k
        exact le_of_eq (congrArg (fun v : ℝ^3 ↦ ‖v‖)
          (fderiv_auxiliaryPerp_apply hx (EuclideanSpace.single k (1 : ℝ)))))
  have hd : ∫ x, ∑ k : Fin 3, ‖fderiv ℝ vbar x (EuclideanSpace.single k 1)‖ ^ 2 =
      gradVbarSq := rfl
  rw [hd] at hyoung
  exact hyoung

/-- **A bound of the gradient of the projected trial from bounds of the raw trial.** Let
`‖∇w̄‖² ≤ G` for the stored trial `w̄ = rawAuxiliary`, `|⟨w̄, v̄⟩| ≤ g` and `gradVbarSq ≤ d`.
Then for every `η > 0`, `‖∇w⊥‖² ≤ (1+η) G + (1+1/η) g² d` for the projected trial
`w⊥ = auxiliaryPerp`. This is the hypothesis `hw₁` of `eigenvalue_functional_le_of_coeff` and of
`eigenvalue_functional_le_of_bounds` with
`w₁ = (1+η) G + (1+1/η) g² d`, so that hypothesis needs no integral of the projected trial.
The proof is `integral_sum_norm_sq_fderiv_auxiliaryPerp_le_young` with `⟨w̄, v̄⟩² ≤ g²` and
`0 ≤ gradVbarSq ≤ d`. -/
theorem integral_sum_norm_sq_fderiv_auxiliaryPerp_le_of_raw {η G g d : ℝ} (hη : 0 < η)
    (hG : ∫ x, ∑ i : Fin 3,
      ‖fderiv ℝ rawAuxiliary.cartesianVelocity x (EuclideanSpace.single i 1)‖ ^ 2 ≤ G)
    (hg : |∫ y, ⟪rawAuxiliary.cartesianVelocity y, vbar y⟫| ≤ g) (hd : gradVbarSq ≤ d) :
    ∫ x, ∑ i : Fin 3, ‖fderiv ℝ auxiliaryPerp x (EuclideanSpace.single i 1)‖ ^ 2 ≤
      (1 + η) * G + (1 + 1 / η) * (g ^ 2 * d) := by
  have hη1 : 0 ≤ 1 + η := by linarith
  have hη2 : 0 ≤ 1 + 1 / η := by positivity
  have hγ : (∫ y, ⟪rawAuxiliary.cartesianVelocity y, vbar y⟫) ^ 2 ≤ g ^ 2 :=
    sq_le_sq' (abs_le.mp hg).1 (abs_le.mp hg).2
  have h2 : (∫ y, ⟪rawAuxiliary.cartesianVelocity y, vbar y⟫) ^ 2 * gradVbarSq ≤ g ^ 2 * d :=
    mul_le_mul hγ hd gradVbarSq_nonneg (sq_nonneg g)
  exact (integral_sum_norm_sq_fderiv_auxiliaryPerp_le_young hη).trans
    (add_le_add (mul_le_mul_of_nonneg_left hG hη1) (mul_le_mul_of_nonneg_left h2 hη2))

end NavierStokes.Nonuniqueness.Exact.November
