/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.MapNorms
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.GradNorms
public import PDE.Fluid.NavierStokes.Nonuniqueness.BallCorrection
public import PDE.Fluid.NavierStokes.Stationary.StrainPairing
public import Upstream.PDEAtlas.Fluid.NavierStokes.Stationary.MassPairing

/-!
# A finite-rank correction on `H¹(ℝ³)³` as a map on functions

## Motivation

The finite-rank maps `G` of (4.26) and (4.46) of arXiv:2509.25116v3 act on `H¹(ℝ³)³`:
`G W = ∑ⱼ ⟨qⱼ, W⟩ Φⱼ` with classes `qⱼ ∈ L²(ℝ³)³` and fields `Φⱼ ∈ H¹(ℝ³)³`. The printed bounds
`Θ_φ`, `Θ_∇φ`, `Θ_s` (pp. 43, 46) are about functions: `f ↦ ∑ⱼ ⟨f, qⱼ⟩ φⱼ` for square integrable
`f`. When is a bound of the map on functions a bound of the operator on `H¹`?

## The idea

Always. The representative of `G W` is the function `∑ⱼ ⟨W, qⱼ⟩ φⱼ` of the representative of `W`,
almost everywhere, when the functions `φⱼ` represent the `Φⱼ`; the weak gradient of `G W` is the
same combination of the derivatives of the `φⱼ`, when these are the weak gradients of the `Φⱼ`.
The `L²` norms and pairings of elements of `H¹` are integrals of their representatives. So a
bound for all square integrable `f` applies at the representative of `W`.

## Main results

All for all finite families `qⱼ` of square integrable functions and `Φⱼ` of fields of `H¹(ℝ³)³`
with given representatives `φⱼ`.

* `inner_massField_massCLM_representative`: `⟨q, W⟩_{L²} = ∫ ⟨W, q⟩` with the representative of
  `W`.
* `representative_finiteRankCorrection_ae`, `gradientRepresentative_finiteRankCorrection_ae`:
  the representative and the weak gradient of `G W` as functions.
* `norm_massCLM_finiteRankCorrection_le`: `‖∑ⱼ ⟨f, qⱼ⟩ φⱼ‖_{L²} ≤ C ‖f‖_{L²}` for all `f` gives
  `‖G W‖_{L²} ≤ C ‖W‖_{L²}`.
* `norm_gradientCLM_finiteRankCorrection_le`: the same for `‖∇(G W)‖_{L²}`, with the Frobenius
  norm of the matrix.
* `abs_inner_massCLM_add_finiteRankCorrection_le`: `|⟨f + ∑ⱼ ⟨f, qⱼ⟩ φⱼ, f⟩| ≤ Θ ‖f‖²` for all `f`
  gives `|⟨W + G W, W⟩_{L²}| ≤ Θ ‖W‖²_{L²}`.

## Relations

The maps are PDEAtlas's `finiteRankCorrection`. The representative and the gradient of a
combination are level 8's `FiniteRank.representative_sum_smul_ae` and
`FiniteRank.gradientRepresentative_sum_smul_ae`; level 8's
`FiniteRank.norm_massCLM_sum_smul_velocityH1_sq` is the first bound for the fields of its even
layout. The module belongs next to these, in `Profile/FiniteRank/`, which this library does not
edit. `Candidates/SobolevFields.lean` applies the results to the maps `G^U`, `G^v` of the
November data, with (4.79) to (4.82) and the bound of `Θ_s`.

## What stays open

Nothing.
-/

@[expose] public noncomputable section

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace PDE
open scoped ENNReal RealInnerProductSpace Sobolev SobolevSpace.WholeSpaceHilbert

namespace NavierStokes.Nonuniqueness

local notation "H" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))

/-- The pairing of the class of a square integrable field with an `H¹` field is the integral
against the representative of the `H¹` field. It is PDEAtlas's
`Selfsimilar.inner_massField_massCLM` at the field's own representative, with the inner product
in the order of the coordinates `⟨W, q⟩` of a finite-rank map. -/
theorem inner_massField_massCLM_representative {q : ℝ^3 → ℝ^3} (hq : MemLp q 2 volume) (W : H) :
    ⟪Selfsimilar.massField q hq, Stationary.massCLM W⟫ =
      ∫ y, ⟪Stationary.representative W y, q y⟫ := by
  rw [Selfsimilar.inner_massField_massCLM hq W (Stationary.memLp_representative W) (ae_eq_refl _)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ real_inner_comm _ _)

variable {F : Type*} [Fintype F] {q : F → ℝ^3 → ℝ^3} (hq : ∀ j, MemLp (q j) 2 volume)
  {Φ : F → H} {φ : F → ℝ^3 → ℝ^3}

/-- **The finite-rank correction as a function**, for all finite families: the representative of
`G W = ∑ⱼ ⟨qⱼ, W⟩ Φⱼ` is `∑ⱼ ⟨W, qⱼ⟩ φⱼ` almost everywhere, for functions `φⱼ` that represent the
`Φⱼ` and with `W` its own representative. -/
theorem representative_finiteRankCorrection_ae
    (hΦ : ∀ j, Stationary.representative (Φ j) =ᵐ[volume] φ j) (W : H) :
    ∀ᵐ x ∂volume, Stationary.representative (finiteRankCorrection
      (fun j ↦ Selfsimilar.massField (q j) (hq j)) Φ W) x =
        ∑ j, (∫ y, ⟪Stationary.representative W y, q j y⟫) • φ j x := by
  rw [finiteRankCorrection_apply]
  filter_upwards [FiniteRank.representative_sum_smul_ae Finset.univ
    (fun j ↦ ⟪Selfsimilar.massField (q j) (hq j), Stationary.massCLM W⟫) Φ,
    ae_all_iff.mpr hΦ] with x h1 h2
  rw [h1, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Pi.smul_apply, inner_massField_massCLM_representative, h2 j]

/-- **The gradient of the finite-rank correction as a function**, for all finite families: the
entries of the weak gradient of `G W` are those of `∑ⱼ ⟨W, qⱼ⟩ ∇φⱼ` almost everywhere, when the
weak gradients of the `Φⱼ` are the classical derivatives of the `φⱼ`. -/
theorem gradientRepresentative_finiteRankCorrection_ae
    (hΦ : ∀ j, ∀ᵐ x ∂(volume : Measure (ℝ^3)), ∀ k i,
      Stationary.gradientRepresentative (Φ j) x k i =
        fderiv ℝ (φ j) x (EuclideanSpace.single i 1) k) (W : H) :
    ∀ᵐ x ∂(volume : Measure (ℝ^3)), ∀ k i, Stationary.gradientRepresentative
      (finiteRankCorrection (fun j ↦ Selfsimilar.massField (q j) (hq j)) Φ W) x k i =
        (∑ j, (∫ y, ⟪Stationary.representative W y, q j y⟫) •
          fderiv ℝ (φ j) x (EuclideanSpace.single i 1)) k := by
  rw [finiteRankCorrection_apply]
  filter_upwards [ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun i ↦
      FiniteRank.gradientRepresentative_sum_smul_ae Finset.univ
        (fun j ↦ ⟪Selfsimilar.massField (q j) (hq j), Stationary.massCLM W⟫) Φ k i,
    ae_all_iff.mpr hΦ] with x h1 h2 k i
  rw [h1 k i]
  simp only [h2, inner_massField_massCLM_representative, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- **A bound of a finite-rank map on functions is a bound of the map on `H¹(ℝ³)³`**, for all
finite families: if `‖∑ⱼ ⟨f, qⱼ⟩ φⱼ‖_{L²} ≤ C ‖f‖_{L²}` for every `f ∈ L²(ℝ³)³`, then the
correction `W ↦ ∑ⱼ ⟨qⱼ, W⟩ Φⱼ` built from the `L²` elements of the `qⱼ` and from `H¹` fields
`Φⱼ` with representatives `φⱼ` satisfies `‖G W‖_{L²} ≤ C ‖W‖_{L²}`. -/
theorem norm_massCLM_finiteRankCorrection_le
    (hΦ : ∀ j, Stationary.representative (Φ j) =ᵐ[volume] φ j) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ f : ℝ^3 → ℝ^3, MemLp f 2 volume →
      ∫ x, ‖∑ j, (∫ y, ⟪f y, q j y⟫) • φ j x‖ ^ 2 ≤ C ^ 2 * ∫ x, ‖f x‖ ^ 2) (W : H) :
    ‖Stationary.massCLM (finiteRankCorrection
      (fun j ↦ Selfsimilar.massField (q j) (hq j)) Φ W)‖ ≤ C * ‖Stationary.massCLM W‖ := by
  have h1 := h (Stationary.representative W) (Stationary.memLp_representative W)
  have h2 : ∫ x, ‖∑ j, (∫ y, ⟪Stationary.representative W y, q j y⟫) • φ j x‖ ^ 2 =
      ‖Stationary.massCLM (finiteRankCorrection
        (fun j ↦ Selfsimilar.massField (q j) (hq j)) Φ W)‖ ^ 2 := by
    rw [← Stationary.integral_norm_representative_sq]
    refine integral_congr_ae ?_
    filter_upwards [representative_finiteRankCorrection_ae hq hΦ W] with x hx
    rw [hx]
  rw [h2, Stationary.integral_norm_representative_sq, ← mul_pow] at h1
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).1 h1

/-- **A bound of the gradient of a finite-rank map on functions is a bound on `H¹(ℝ³)³`**, for
all finite families: if `‖∑ⱼ ⟨f, qⱼ⟩ ∇φⱼ‖_{L²} ≤ C ‖f‖_{L²}` for every `f ∈ L²(ℝ³)³`, with the
Frobenius norm of the matrix, then `‖∇(G W)‖_{L²} ≤ C ‖W‖_{L²}`. -/
theorem norm_gradientCLM_finiteRankCorrection_le
    (hΦ : ∀ j, ∀ᵐ x ∂(volume : Measure (ℝ^3)), ∀ k i,
      Stationary.gradientRepresentative (Φ j) x k i =
        fderiv ℝ (φ j) x (EuclideanSpace.single i 1) k) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ f : ℝ^3 → ℝ^3, MemLp f 2 volume →
      ∫ x, ∑ i : Fin 3, ‖∑ j, (∫ y, ⟪f y, q j y⟫) •
        fderiv ℝ (φ j) x (EuclideanSpace.single i 1)‖ ^ 2 ≤ C ^ 2 * ∫ x, ‖f x‖ ^ 2) (W : H) :
    ‖Stationary.gradientCLM (finiteRankCorrection
      (fun j ↦ Selfsimilar.massField (q j) (hq j)) Φ W)‖ ≤ C * ‖Stationary.massCLM W‖ := by
  have h1 := h (Stationary.representative W) (Stationary.memLp_representative W)
  have h2 : ∫ x, ∑ i : Fin 3, ‖∑ j, (∫ y, ⟪Stationary.representative W y, q j y⟫) •
      fderiv ℝ (φ j) x (EuclideanSpace.single i 1)‖ ^ 2 =
      ‖Stationary.gradientCLM (finiteRankCorrection
        (fun j ↦ Selfsimilar.massField (q j) (hq j)) Φ W)‖ ^ 2 := by
    rw [← Stationary.integral_sum_gradientRepresentative_sq]
    refine integral_congr_ae ?_
    filter_upwards [gradientRepresentative_finiteRankCorrection_ae hq hΦ W] with x hx
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hx k i]
  rw [h2, Stationary.integral_norm_representative_sq, ← mul_pow] at h1
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).1 h1

/-- **A bound of the quadratic form of `I + G` on functions is a bound on `H¹(ℝ³)³`**, for all
finite families: if `|⟨f + ∑ⱼ ⟨f, qⱼ⟩ φⱼ, f⟩| ≤ Θ ‖f‖²_{L²}` for every `f ∈ L²(ℝ³)³`, then
`|⟨W + G W, W⟩_{L²}| ≤ Θ ‖W‖²_{L²}` for every `W ∈ H¹(ℝ³)³`. -/
theorem abs_inner_massCLM_add_finiteRankCorrection_le
    (hΦ : ∀ j, Stationary.representative (Φ j) =ᵐ[volume] φ j) {Θ : ℝ}
    (h : ∀ f : ℝ^3 → ℝ^3, MemLp f 2 volume →
      |∫ x, ⟪f x + ∑ j, (∫ y, ⟪f y, q j y⟫) • φ j x, f x⟫| ≤ Θ * ∫ x, ‖f x‖ ^ 2) (W : H) :
    |⟪Stationary.massCLM (W + finiteRankCorrection
        (fun j ↦ Selfsimilar.massField (q j) (hq j)) Φ W), Stationary.massCLM W⟫| ≤
      Θ * ‖Stationary.massCLM W‖ ^ 2 := by
  have hW := Stationary.memLp_representative W
  have h1 := h (Stationary.representative W) hW
  rw [Stationary.integral_norm_representative_sq] at h1
  have hrep : Stationary.representative (W + finiteRankCorrection
      (fun j ↦ Selfsimilar.massField (q j) (hq j)) Φ W) =ᵐ[volume] fun x ↦
        Stationary.representative W x +
          ∑ j, (∫ y, ⟪Stationary.representative W y, q j y⟫) • φ j x := by
    filter_upwards [Stationary.representative_add_ae W (finiteRankCorrection
      (fun j ↦ Selfsimilar.massField (q j) (hq j)) Φ W),
      representative_finiteRankCorrection_ae hq hΦ W] with x h2 h3
    rw [h2, Pi.add_apply, h3]
  rw [Stationary.inner_massCLM_eq_integral
    ((Stationary.memLp_representative _).ae_eq hrep) hW hrep Filter.EventuallyEq.rfl]
  exact h1

end NavierStokes.Nonuniqueness
