/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Fluid.NavierStokes.Nonuniqueness.Localized.Basic

/-!
# The cutoff field, the linear coefficient and the forcing of a localization

## Motivation

PDEAtlas defines the cutoff field `U_cut`, the coefficient `L_far` and the forcing `F` of the
correction equation (Hou, Wang and Yang, arXiv:2509.25116v3, p. 17, (2.26) to (2.28)) for its
explicit remainder `w`. What do they need from `w`?

## The idea

Only that `w` lies in `L⁴`. The cutoff field is the heat flow `u_cut(t) = -e^{tΔ} w` in
similarity variables,

`U_cut(τ, ξ) = -e^{τ/2} (e^{e^τ Δ} w)(e^{τ/2} ξ) = -(G₁ * w_τ)(ξ)`, `w_τ(x) = e^{τ/2} w(e^{τ/2} x)`,

and the heat kernel `G₁` at time one maps `L⁴` into every `W^{k,r}`, `4 ≤ r ≤ ∞`. So `U_cut` is
a continuous path there with `‖U_cut(τ)‖_{W^{k,r}} ≤ C_k e^{τ/8} ‖w‖_{L⁴}`. The coefficient
`L_far(τ) v = -Π(U_cut·∇v + v·∇U_cut)` is the transport by `U_cut` in `W^{k+1,∞}`, and the
forcing `F(τ) = -Π(U_cut·∇U_cut + Ũ·∇U_cut + U_cut·∇Ũ)` is a sum of products of `W^{k,4}`
fields. Both are continuous in `τ` and decay like `e^{τ/8}` on `τ ≤ 0`.

## Main results

All for **all** localizations `L` of the far field of an unstable profile.

* `cutoffField`, `cutoffField_eq_conv`, `contDiff_cutoffField`: the cutoff field as a function.
* `cutoffSobolev`, `continuous_cutoffSobolev`, `baseRepresentative_cutoffSobolev`,
  `norm_cutoffSobolev_le` (all `k`, all `4 ≤ r ≤ ∞`, all `τ`): the cutoff field in
  `W^{k,r}(ℝ³)`, with (2.26) in the form `C_k e^{τ/8} ‖w‖_{L⁴}`.
* `cutoffCoefficient`, `continuous_cutoffCoefficient`, `norm_cutoffCoefficient_le` (all `k`,
  all `τ`): `L_far(τ)` from `H^{k+1}` to `H^k`, with the first bound of (2.28).
* `cutoffForcing`, `continuous_cutoffForcing`, `norm_cutoffForcing_le` (all `k`, `τ ≤ 0`):
  `F(τ)` in `H^k`, with the third bound of (2.28).
* `profileConvection_cutoffSobolev_base_ae`, `cutoffConvection_base_ae`: the components of the
  transport and of the unprojected forcing, almost everywhere.

## Relations

The definitions and proofs are those of PDEAtlas's `cutoffField`, `cutoffSobolev`,
`cutoffCoefficient`, `cutoffConvection` and `cutoffForcing`, with its explicit remainder
replaced by the remainder of `L`. PDEAtlas's objects are the case
`UnstableProfile.explicitLocalization`: `cutoffField_explicitLocalization`,
`cutoffSobolev_explicitLocalization`, `cutoffCoefficient_explicitLocalization` and
`cutoffForcing_explicitLocalization`, by `rfl`. No such theorem is stated for
`cutoffConvection`. Uses `gaussianFlowOneDilateWkp`, `profileTransport` and
`lebesgueConvection`. Used by every module of this folder.

## What stays open

The bounds are in terms of `‖w‖_{L⁴}`. That this norm is at most a constant times `R^{-1/4}`
for the explicit remainder at radius `R`, and the paths of `L_far` and `F` in the weights of the
fixed point, stay with PDEAtlas's `CutoffField`.
-/

@[expose] public noncomputable section

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace HeatEquation.WholeSpace
open PDE.Analysis.Evolution NavierStokes.SobolevConvection IncompressibleFlow
open scoped ENNReal Sobolev BoundedContinuousFunction

namespace NavierStokes.Nonuniqueness.UnstableProfile.Localization

set_option linter.missingDocs true

variable {D : UnstableProfile} (L : D.Localization)

/-! ### The cutoff field -/

/-- The cutoff field `U_cut(τ, ξ) = -e^{τ/2} (e^{e^τ Δ} w)(e^{τ/2} ξ)` in similarity variables,
the heat flow `u_cut(t) = -e^{tΔ} w` of the remainder `w` of a localization of the far
field `‖x‖⁻¹ A(x)`. -/
def cutoffField (τ : ℝ) (ξ : ℝ^3) : ℝ^3 :=
  -(Real.exp (τ / 2) • gaussianFlow (Real.exp τ)
    L.remainder (Real.exp (τ / 2) • ξ))

/-- The cutoff field is minus the time-one heat flow of the rescaled remainder:
`U_cut(τ) = -(G₁ * w_τ)` with `w_τ(x) = e^{τ/2} w(e^{τ/2} x)`. -/
theorem cutoffField_eq_conv (τ : ℝ) :
    cutoffField L τ = -gaussianFlow 1 (fun x ↦ Real.exp (τ / 2) •
      L.remainder (Real.exp (τ / 2) • x)) := by
  funext ξ
  have hscale := gaussianFlow_scaling (Real.exp_pos (τ / 2)) 1
    L.remainder ξ
  rw [mul_one, sq, ← Real.exp_add, add_halves] at hscale
  rw [cutoffField, hscale, Pi.neg_apply,
    gaussianFlow_const_smul 1 (Real.exp (τ / 2))
      (fun x ↦ L.remainder (Real.exp (τ / 2) • x))]
  rfl

/-- The cutoff field is the time-one heat flow of the rescaled negative remainder. -/
theorem cutoffField_eq_gaussianFlow_neg (τ : ℝ) :
    cutoffField L τ = gaussianFlow 1 (fun x ↦ Real.exp (τ / 2) •
      (-L.remainder) (Real.exp (τ / 2) • x)) := by
  rw [cutoffField_eq_conv]
  have h := gaussianFlow_const_smul 1 (-1 : ℝ) (fun x ↦ Real.exp (τ / 2) •
    L.remainder (Real.exp (τ / 2) • x))
  rw [neg_one_smul] at h
  rw [← h]
  congr 1
  funext x
  simp only [Pi.neg_apply, smul_neg, neg_one_smul]

/-- The cutoff field is smooth. -/
theorem contDiff_cutoffField (τ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (cutoffField L τ) := by
  rw [cutoffField_eq_gaussianFlow_neg]
  exact contDiff_gaussianFlow_one_dilate L.memLp_four_remainder.neg
    (by norm_num) τ

/-- The components of the cutoff field `U_cut(τ)` as elements of `W^{k,r}(ℝ³)`, `4 ≤ r ≤ ∞`. -/
def cutoffSobolev (k : ℕ) {r : ℝ≥0∞} (hr : 4 ≤ r) (τ : ℝ) : Fin 3 → W^{k,r}(ℝ^3) :=
  gaussianFlowOneDilateWkp (-L.remainder)
    L.memLp_four_remainder.neg (by norm_num) hr k τ

/-- The cutoff field is a continuous path in `W^{k,r}(ℝ³)` for every `k` and `4 ≤ r ≤ ∞`. -/
theorem continuous_cutoffSobolev (k : ℕ) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 4 ≤ r) :
    Continuous (cutoffSobolev L k hr) :=
  continuous_gaussianFlowOneDilateWkp (-L.remainder)
    L.memLp_four_remainder.neg (by norm_num) (by norm_num) hr k

/-- The base representatives of `cutoffSobolev` are the components of the cutoff field. -/
theorem baseRepresentative_cutoffSobolev (k : ℕ) {r : ℝ≥0∞} (hr : 4 ≤ r) (τ : ℝ) (i : Fin 3) :
    baseRepresentative (cutoffSobolev L k hr τ i) =ᵐ[volume]
      fun x ↦ cutoffField L τ x i := by
  rw [cutoffField_eq_gaussianFlow_neg]
  exact baseRepresentative_gaussianFlowOneDilateWkp _ _ _ hr k τ i

/-- The weak partial derivative `∂ⱼ` of the `i`-th component of `cutoffSobolev` is the
classical one almost everywhere. -/
theorem baseRepresentative_partialDerivCLM_cutoffSobolev (k : ℕ) {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hr : 4 ≤ r) (τ : ℝ) (i j : Fin 3) :
    baseRepresentative (partialDerivCLM j (cutoffSobolev L (k + 1) hr τ i)) =ᵐ[volume]
      fun x ↦ fderiv ℝ (cutoffField L τ) x (EuclideanSpace.single j 1) i := by
  rw [cutoffField_eq_gaussianFlow_neg]
  exact baseRepresentative_partialDerivCLM_vectorWkpOfContDiff _
    (contDiff_gaussianFlow_one_dilate L.memLp_four_remainder.neg (by norm_num) τ)
    (fun m _ ↦ memLp_iteratedFDeriv_gaussianFlow_one_dilate
      L.memLp_four_remainder.neg (by norm_num) hr τ m) i j

/-- The smoothing bound `‖U_cut(τ)‖_{W^{k,r}} ≤ C_k e^{τ/8} ‖w‖_{L⁴}`. -/
theorem norm_cutoffSobolev_le (k : ℕ) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 4 ≤ r) (τ : ℝ) :
    ‖cutoffSobolev L k hr τ‖ ≤ cutoffSobolevConstant k r * Real.exp (τ / 8) *
      (eLpNorm L.remainder 4 volume).toReal := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg (cutoffSobolevConstant_nonneg k r)
    (Real.exp_pos _).le) ENNReal.toReal_nonneg)).mpr fun i ↦ ?_
  have h := norm_gaussianFlowOneDilateWkp_le
    (-L.remainder)
    L.memLp_four_remainder.neg (by norm_num) hr k τ i
  rw [eLpNorm_neg] at h
  have hexp : τ / 2 * (1 - ((3 : ℕ) : ℝ) * (4 : ℝ≥0∞)⁻¹.toReal) = τ / 8 := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    push_cast
    ring
  rw [hexp] at h
  exact h

/-! ### The linear coefficient -/

/-- The linear coefficient `L_far(τ) v = -Π(U_cut(τ)·∇v + v·∇U_cut(τ))` of the correction
equation, from vector `H^{k+1}` to vector `H^k`. -/
def cutoffCoefficient (k : ℕ) (τ : ℝ) : VectorH 3 (k + 1) →L[ℝ] VectorH 3 k :=
  profileTransport k (cutoffSobolev L (k + 1) le_top τ)

/-- The linear coefficient is the Leray projection of the unprojected transport. -/
theorem cutoffCoefficient_apply (k : ℕ) (τ : ℝ) (v : VectorH 3 (k + 1)) :
    cutoffCoefficient L k τ v =
      -leraySobolev 3 k (profileConvection k (cutoffSobolev L (k + 1) le_top τ) v) :=
  rfl

/-- The linear coefficient takes values in solenoidal fields. -/
theorem leraySobolev_cutoffCoefficient (k : ℕ) (τ : ℝ) (v : VectorH 3 (k + 1)) :
    leraySobolev 3 k (cutoffCoefficient L k τ v) = cutoffCoefficient L k τ v :=
  leraySobolev_profileTransport k _ v

/-- The components of the unprojected transport in the linear coefficient are
`∑ᵢ (U_cut,ᵢ ∂ᵢvⱼ + ∂ᵢU_cut,ⱼ vᵢ)` almost everywhere. -/
theorem profileConvection_cutoffSobolev_base_ae (k : ℕ) (τ : ℝ) (v : VectorH 3 (k + 1))
    (j : Fin 3) :
    baseRepresentative (profileConvection k (cutoffSobolev L (k + 1) le_top τ) v j)
      =ᵐ[volume] fun x ↦ ∑ i : Fin 3,
        (cutoffField L τ x i * baseRepresentative (partialDerivCLM i (v j)) x +
          fderiv ℝ (cutoffField L τ) x (EuclideanSpace.single i 1) j *
            baseRepresentative (v i) x) := by
  filter_upwards [profileConvection_base_ae k (cutoffSobolev L (k + 1) le_top τ) v j,
    ae_all_iff.mpr fun i ↦ baseRepresentative_cutoffSobolev L (k + 1) le_top τ i,
    ae_all_iff.mpr fun i ↦ baseRepresentative_partialDerivCLM_cutoffSobolev L k le_top τ j i]
    with x hx h0 h1
  rw [hx]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [h0 i, h1 i]

/-- The linear coefficient depends continuously on `τ` in the operator norm. -/
theorem continuous_cutoffCoefficient (k : ℕ) : Continuous (cutoffCoefficient L k) :=
  (continuous_profileTransport k).comp (continuous_cutoffSobolev L (k + 1) le_top)

/-- The bound `2 · 3² · wkTopMultiplierNormBound 3 k · C_{k+1} ‖w‖_{L⁴}` of the linear
coefficient, with `C_{k+1} = cutoffSobolevConstant (k + 1) ∞`. -/
def cutoffCoefficientBound (k : ℕ) : ℝ :=
  profileTransportBound 3 k * cutoffSobolevConstant (k + 1) ⊤ *
    (eLpNorm L.remainder 4 volume).toReal

/-- The bound `cutoffCoefficientBound L k` of the linear coefficient is nonnegative. -/
theorem cutoffCoefficientBound_nonneg (k : ℕ) : 0 ≤ cutoffCoefficientBound L k :=
  mul_nonneg (mul_nonneg (profileTransportBound_nonneg 3 k)
    (cutoffSobolevConstant_nonneg (k + 1) ⊤)) ENNReal.toReal_nonneg

/-- The linear coefficient decays like `e^{τ/8}`. -/
theorem norm_cutoffCoefficient_le (k : ℕ) (τ : ℝ) :
    ‖cutoffCoefficient L k τ‖ ≤ cutoffCoefficientBound L k * Real.exp (τ / 8) := by
  refine (norm_profileTransport_le k _).trans ?_
  calc
    _ ≤ profileTransportBound 3 k * (cutoffSobolevConstant (k + 1) ⊤ * Real.exp (τ / 8) *
        (eLpNorm L.remainder 4 volume).toReal) :=
      mul_le_mul_of_nonneg_left (norm_cutoffSobolev_le L (k + 1) le_top τ)
        (profileTransportBound_nonneg 3 k)
    _ = _ := by unfold cutoffCoefficientBound; ring

/-- For `η ≤ 1/8` and `τ ≤ 0` the linear coefficient is at most `e^{ητ}` times its bound. -/
theorem norm_cutoffCoefficient_le_exp (k : ℕ) {η τ : ℝ} (hη : η ≤ 1 / 8) (hτ : τ ≤ 0) :
    ‖cutoffCoefficient L k τ‖ ≤ Real.exp (η * τ) * cutoffCoefficientBound L k := by
  refine (norm_cutoffCoefficient_le L k τ).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith))
    (cutoffCoefficientBound_nonneg L k)

/-! ### The forcing -/

/-- The unprojected forcing `U_cut·∇U_cut + Ũ·∇U_cut + U_cut·∇Ũ` in vector `H^k`, from the `L⁴`
convection of the cutoff field and the profile. -/
def cutoffConvection (k : ℕ) (τ : ℝ) : VectorH 3 k :=
  lebesgueConvection k (cutoffSobolev L k le_rfl τ) (cutoffSobolev L (k + 1) le_rfl τ) +
    lebesgueConvection k (D.velocityWkFour k) (cutoffSobolev L (k + 1) le_rfl τ) +
    lebesgueConvection k (cutoffSobolev L k le_rfl τ) (D.velocityWkFour (k + 1))

/-- The forcing `F(τ) = -Π(U_cut·∇U_cut + Ũ·∇U_cut + U_cut·∇Ũ)` of the correction equation, in
vector `H^k`. -/
def cutoffForcing (k : ℕ) (τ : ℝ) : VectorH 3 k :=
  -leraySobolev 3 k (cutoffConvection L k τ)

/-- The forcing is solenoidal. -/
theorem leraySobolev_cutoffForcing (k : ℕ) (τ : ℝ) :
    leraySobolev 3 k (cutoffForcing L k τ) = cutoffForcing L k τ := by
  rw [cutoffForcing, map_neg, leraySobolev_idempotent]

/-- The components of the unprojected forcing are
`∑ᵢ (U_cut,ᵢ ∂ᵢU_cut,ⱼ + Ũᵢ ∂ᵢU_cut,ⱼ + U_cut,ᵢ ∂ᵢŨⱼ)` almost everywhere. -/
theorem cutoffConvection_base_ae (k : ℕ) (τ : ℝ) (j : Fin 3) :
    baseRepresentative (cutoffConvection L k τ j) =ᵐ[volume] fun x ↦ ∑ i : Fin 3,
      (cutoffField L τ x i *
          fderiv ℝ (cutoffField L τ) x (EuclideanSpace.single i 1) j +
        D.U x i * fderiv ℝ (cutoffField L τ) x (EuclideanSpace.single i 1) j +
        cutoffField L τ x i * fderiv ℝ D.U x (EuclideanSpace.single i 1) j) := by
  have hadd₁ := baseRepresentative_add_ae
    (lebesgueConvection k (cutoffSobolev L k le_rfl τ) (cutoffSobolev L (k + 1) le_rfl τ) j +
      lebesgueConvection k (D.velocityWkFour k) (cutoffSobolev L (k + 1) le_rfl τ) j)
    (lebesgueConvection k (cutoffSobolev L k le_rfl τ) (D.velocityWkFour (k + 1)) j)
  have hadd₂ := baseRepresentative_add_ae
    (lebesgueConvection k (cutoffSobolev L k le_rfl τ) (cutoffSobolev L (k + 1) le_rfl τ) j)
    (lebesgueConvection k (D.velocityWkFour k) (cutoffSobolev L (k + 1) le_rfl τ) j)
  simp only [domainMeasure, Measure.restrict_univ] at hadd₁ hadd₂
  filter_upwards [hadd₁, hadd₂,
    lebesgueConvection_base_ae k (cutoffSobolev L k le_rfl τ)
      (cutoffSobolev L (k + 1) le_rfl τ) j,
    lebesgueConvection_base_ae k (D.velocityWkFour k) (cutoffSobolev L (k + 1) le_rfl τ) j,
    lebesgueConvection_base_ae k (cutoffSobolev L k le_rfl τ) (D.velocityWkFour (k + 1)) j,
    ae_all_iff.mpr fun i ↦ baseRepresentative_cutoffSobolev L k le_rfl τ i,
    ae_all_iff.mpr fun i ↦ baseRepresentative_partialDerivCLM_cutoffSobolev L k le_rfl τ j i,
    ae_all_iff.mpr fun i ↦ baseRepresentative_vectorWkpOfContDiff (k := k) (p := 4) D.U
      D.contDiff_U (fun m _ ↦ D.derivatives_memLp_four m) i,
    ae_all_iff.mpr fun i ↦ baseRepresentative_partialDerivCLM_vectorWkpOfContDiff (k := k)
      (p := 4) D.U D.contDiff_U (fun m _ ↦ D.derivatives_memLp_four m) j i]
    with x h₁ h₂ hc₁ hc₂ hc₃ hU hdU hV hdV
  change baseRepresentative ((lebesgueConvection k (cutoffSobolev L k le_rfl τ)
    (cutoffSobolev L (k + 1) le_rfl τ) j + lebesgueConvection k (D.velocityWkFour k)
      (cutoffSobolev L (k + 1) le_rfl τ) j) +
    lebesgueConvection k (cutoffSobolev L k le_rfl τ) (D.velocityWkFour (k + 1)) j) x = _
  rw [h₁, h₂, hc₁, hc₂, hc₃, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hU i, hdU i, ← hV i, ← hdV i]
  rfl

/-- The unprojected forcing depends continuously on `τ`. -/
theorem continuous_cutoffConvection (k : ℕ) : Continuous (cutoffConvection L k) := by
  have h₁ : Continuous (cutoffSobolev L k (le_rfl : (4 : ℝ≥0∞) ≤ 4)) :=
    continuous_cutoffSobolev L k le_rfl
  have h₂ : Continuous (cutoffSobolev L (k + 1) (le_rfl : (4 : ℝ≥0∞) ≤ 4)) :=
    continuous_cutoffSobolev L (k + 1) le_rfl
  have hL := (lebesgueConvection (n := 3) k).continuous
  unfold cutoffConvection
  exact (((hL.comp h₁).clm_apply h₂).add ((hL.comp continuous_const).clm_apply h₂)).add
    ((hL.comp h₁).clm_apply continuous_const)

/-- The forcing depends continuously on `τ`. -/
theorem continuous_cutoffForcing (k : ℕ) : Continuous (cutoffForcing L k) := by
  unfold cutoffForcing
  exact ((leraySobolev 3 k).continuous.comp (continuous_cutoffConvection L k)).neg

/-- The unprojected forcing is bounded by the norms of the cutoff field and of the profile in
`W^{k,4}` and `W^{k+1,4}`. -/
theorem norm_cutoffConvection_le (k : ℕ) (τ : ℝ) :
    ‖cutoffConvection L k τ‖ ≤ (3 : ℝ) ^ 2 * holderProductBound 3 k *
      (‖cutoffSobolev L k (le_rfl : (4 : ℝ≥0∞) ≤ 4) τ‖ *
          ‖cutoffSobolev L (k + 1) (le_rfl : (4 : ℝ≥0∞) ≤ 4) τ‖ +
        ‖D.velocityWkFour k‖ * ‖cutoffSobolev L (k + 1) (le_rfl : (4 : ℝ≥0∞) ≤ 4) τ‖ +
        ‖cutoffSobolev L k (le_rfl : (4 : ℝ≥0∞) ≤ 4) τ‖ * ‖D.velocityWkFour (k + 1)‖) := by
  have h₁ := norm_lebesgueConvection_le k (cutoffSobolev L k le_rfl τ)
    (cutoffSobolev L (k + 1) le_rfl τ)
  have h₂ := norm_lebesgueConvection_le k (D.velocityWkFour k)
    (cutoffSobolev L (k + 1) le_rfl τ)
  have h₃ := norm_lebesgueConvection_le k (cutoffSobolev L k le_rfl τ)
    (D.velocityWkFour (k + 1))
  push_cast at h₁ h₂ h₃
  refine (norm_add₃_le).trans ?_
  calc
    _ ≤ _ := add_le_add (add_le_add h₁ h₂) h₃
    _ = _ := by ring

/-- The bound `3² · holderProductBound 3 k · (C_k C_{k+1} ‖w‖²_{L⁴} +
(‖Ũ‖_{W^{k,4}} C_{k+1} + C_k ‖Ũ‖_{W^{k+1,4}}) ‖w‖_{L⁴})` of the forcing on `τ ≤ 0`, with
`C_k = cutoffSobolevConstant k 4`. -/
def cutoffForcingBound (k : ℕ) : ℝ :=
  (3 : ℝ) ^ 2 * holderProductBound 3 k *
    (cutoffSobolevConstant k 4 * cutoffSobolevConstant (k + 1) 4 *
        (eLpNorm L.remainder 4 volume).toReal ^ 2 +
      (‖D.velocityWkFour k‖ * cutoffSobolevConstant (k + 1) 4 +
          cutoffSobolevConstant k 4 * ‖D.velocityWkFour (k + 1)‖) *
        (eLpNorm L.remainder 4 volume).toReal)

/-- The bound `cutoffForcingBound L k` of the forcing is nonnegative. -/
theorem cutoffForcingBound_nonneg (k : ℕ) : 0 ≤ cutoffForcingBound L k := by
  have := cutoffSobolevConstant_nonneg k 4
  have := cutoffSobolevConstant_nonneg (k + 1) 4
  have := holderProductBound_nonneg 3 k
  unfold cutoffForcingBound
  positivity

/-- On `τ ≤ 0` the forcing decays like `e^{τ/8}`. -/
theorem norm_cutoffForcing_le (k : ℕ) {τ : ℝ} (hτ : τ ≤ 0) :
    ‖cutoffForcing L k τ‖ ≤ cutoffForcingBound L k * Real.exp (τ / 8) := by
  set W := (eLpNorm L.remainder 4 volume).toReal
  set K₁ := cutoffSobolevConstant k 4
  set K₂ := cutoffSobolevConstant (k + 1) 4
  set H := holderProductBound 3 k
  set s := Real.exp (τ / 8)
  have hW : 0 ≤ W := ENNReal.toReal_nonneg
  have hK₁ : 0 ≤ K₁ := cutoffSobolevConstant_nonneg k 4
  have hK₂ : 0 ≤ K₂ := cutoffSobolevConstant_nonneg (k + 1) 4
  have hH : 0 ≤ H := holderProductBound_nonneg 3 k
  have hs : 0 ≤ s := (Real.exp_pos _).le
  have hs1 : s ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hU₁ := norm_nonneg (D.velocityWkFour k)
  have hU₂ := norm_nonneg (D.velocityWkFour (k + 1))
  have ha₁ : ‖cutoffSobolev L k (le_rfl : (4 : ℝ≥0∞) ≤ 4) τ‖ ≤ K₁ * s * W :=
    norm_cutoffSobolev_le L k le_rfl τ
  have ha₂ : ‖cutoffSobolev L (k + 1) (le_rfl : (4 : ℝ≥0∞) ≤ 4) τ‖ ≤ K₂ * s * W :=
    norm_cutoffSobolev_le L (k + 1) le_rfl τ
  rw [cutoffForcing, norm_neg]
  calc
    _ ≤ ‖cutoffConvection L k τ‖ := norm_leraySobolev_le _
    _ ≤ (3 : ℝ) ^ 2 * H * (K₁ * s * W * (K₂ * s * W) + ‖D.velocityWkFour k‖ * (K₂ * s * W) +
        K₁ * s * W * ‖D.velocityWkFour (k + 1)‖) := by
      refine (norm_cutoffConvection_le L k τ).trans ?_
      gcongr
    _ = (3 : ℝ) ^ 2 * H * (K₁ * K₂ * W ^ 2 * s +
        (‖D.velocityWkFour k‖ * K₂ + K₁ * ‖D.velocityWkFour (k + 1)‖) * W) * s := by ring
    _ ≤ (3 : ℝ) ^ 2 * H * (K₁ * K₂ * W ^ 2 * 1 +
        (‖D.velocityWkFour k‖ * K₂ + K₁ * ‖D.velocityWkFour (k + 1)‖) * W) * s := by
      gcongr
    _ = cutoffForcingBound L k * s := by unfold cutoffForcingBound; ring

/-- For `η ≤ 1/16` and `τ ≤ 0` the forcing is at most `e^{2ητ}` times its bound. -/
theorem norm_cutoffForcing_le_exp (k : ℕ) {η τ : ℝ} (hη : η ≤ 1 / 16) (hτ : τ ≤ 0) :
    ‖cutoffForcing L k τ‖ ≤ Real.exp (2 * η * τ) * cutoffForcingBound L k := by
  refine (norm_cutoffForcing_le L k hτ).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith))
    (cutoffForcingBound_nonneg L k)

/-! ### The explicit localization of PDEAtlas -/

/-- PDEAtlas's cutoff field is the cutoff field of its explicit localization. -/
theorem cutoffField_explicitLocalization (D : UnstableProfile) {R : ℝ} (hR : 0 < R) :
    cutoffField (D.explicitLocalization R hR) = Nonuniqueness.cutoffField D R :=
  rfl

/-- PDEAtlas's cutoff field in `W^{k,r}` is the one of its explicit localization. -/
theorem cutoffSobolev_explicitLocalization (D : UnstableProfile) {R : ℝ} (hR : 0 < R) (k : ℕ)
    {r : ℝ≥0∞} (hr : 4 ≤ r) :
    cutoffSobolev (D.explicitLocalization R hR) k hr = Nonuniqueness.cutoffSobolev D R k hr :=
  rfl

/-- PDEAtlas's `L_far` is the one of its explicit localization. -/
theorem cutoffCoefficient_explicitLocalization (D : UnstableProfile) {R : ℝ} (hR : 0 < R)
    (k : ℕ) :
    cutoffCoefficient (D.explicitLocalization R hR) k = Nonuniqueness.cutoffCoefficient D R k :=
  rfl

/-- PDEAtlas's forcing `F` is the one of its explicit localization. -/
theorem cutoffForcing_explicitLocalization (D : UnstableProfile) {R : ℝ} (hR : 0 < R) (k : ℕ) :
    cutoffForcing (D.explicitLocalization R hR) k = Nonuniqueness.cutoffForcing D R k :=
  rfl

end NavierStokes.Nonuniqueness.UnstableProfile.Localization
