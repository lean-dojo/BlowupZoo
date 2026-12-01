/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TransverseCoframeRegularity.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Amplification.LocalizedAmplitudeComparison
public import Euler.Torus.Amplification.LocalizedSeed

/-!
# Smoothness of the two maps between the fixed plane and the moving transverse plane

The lift, a deformation `F` restricted to the fixed plane perpendicular to `k`, and the pullback
`G (Id - P_κ)` with `κ = Gᵀ k ≠ 0` are as smooth in a parameter `q` as `F` and `G` are.
`TorusEuler.LocalizedAmplitude.contDiffOn_coframePullback`: if `G` is `C^n` on a set `S` and
`(G q)ᵀ k ≠ 0` for every `q` in `S`, then `q ↦ coframePullback k (G q)` is `C^n` on `S`.
`TorusEuler.LocalizedAmplitude.contDiffOn_coframeLift` is the statement for the lift, which needs no
such condition. `Euler.Torus.Hierarchy.SeedDerivativeBudgets` and
`Euler.Torus.Hierarchy.TransverseNorms` use both.

## Motivation

The paper solves the transverse equation in coordinates of a fixed plane (Section 5.4, before
(5.18)): `A_⊥` is the deformation `D_a X` restricted to the plane perpendicular to the wave
vector `k` at time zero, and `A_⊥^†` reads the coordinates of the transverse part of a vector.
Are these two maps as smooth in time and label as the deformation and its inverse? This module
proves that they are. Lemma 5.3 differentiates the coordinate equation in the labels at every
order, and the Lean proof of its weighted bound needs this smoothness. That bound controls the
oscillatory correctors of each step of the proof of Theorem 1.1.

## The idea

The lift is the deformation composed with the inclusion of the fixed plane, and the inclusion
is one fixed linear map. The pullback is a fixed orthogonal projection, composed with the
inverse deformation `G`, composed with the projection `Id - P_κ` off the transported wave vector
`κ = Gᵀ k`. The projection `P_κ = κ ⊗ κ / |κ|²` is a smooth function of `κ` where `κ ≠ 0`. So
both maps inherit the class of differentiability of the deformation and of its inverse.

## Main results

* **lemma** `TorusEuler.LocalizedAmplitude.contDiffOn_coframeLift`: if a field `F` of linear maps
  of `ℝ³` is `C^n` on a set `S` of a normed space, then `q ↦ coframeLift k (F q)` is `C^n` on
  `S`.
* **lemma** `TorusEuler.LocalizedAmplitude.contDiffOn_coframePullback`: if `G` is `C^n` on `S`
  and `(G q)ᵀ k ≠ 0` for every `q` in `S`, then `q ↦ coframePullback k (G q)` is `C^n` on `S`.

## Relations

The two maps `TorusEuler.LocalizedAmplitude.coframeLift` and
`TorusEuler.LocalizedAmplitude.coframePullback`, and the identities between them
(`TorusEuler.LocalizedAmplitude.coframe_identities`), are in
`Euler.Torus.Amplification.LocalizedSeed`. The two lemmas are used for the seed on the envelope
in `Euler.Torus.Hierarchy.SeedDerivativeBudgets`
(`TorusEuler.LocalizedAmplitude.contDiff_transverseCoframeFields`) and for the coefficient data
of a parent in `Euler.Torus.Hierarchy.TransverseNorms`
(`TorusEuler.HierarchyTwistedProfile.MeanCoefficients.transverseCoframe_data`).

## What stays open

The module is qualitative. Bounds for the derivatives of the two maps are proved in
`Euler.Torus.Hierarchy.SeedDerivativeBudgets`
(`TorusEuler.LocalizedAmplitude.norm_iteratedFDeriv_transverseCoframeFields_le`). The hypothesis
that the transported wave vector does not vanish is supplied where the lemmas are applied, from
the coefficient data of the parent.
-/

@[expose] public section

open ContinuousLinearMap Set
open scoped ContDiff InnerProductSpace

namespace TorusEuler.LocalizedAmplitude

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Restriction of the forward coframe to the fixed launch plane is smooth: if `F` is of class
`C^n` on a set `S`, then so is `q ↦ coframeLift k (F q)`, the restriction of `F q` to the plane
perpendicular to `k`. With `F` the deformation of a flow this is the smoothness of the matrix
`A_⊥` of the paper, which the coordinate form of the transverse equation uses. The proof
composes `F` with the inclusion of the plane, a fixed linear map. -/
theorem contDiffOn_coframeLift (k : Vec3) {F : P → Vec3 →L[ℝ] Vec3}
    {S : Set P} {n : ℕ∞ω} (hF : ContDiffOn ℝ n F S) :
    ContDiffOn ℝ n (fun q => coframeLift k (F q)) S :=
  hF.clm_comp (contDiffOn_const (c := (transversePlane k).subtypeL))

/-- The projected inverse coframe is smooth wherever the transported covector is nonzero: if
`G` is of class `C^n` on a set `S` and `(G q)ᵀ k ≠ 0` for every `q` in `S`, then
`q ↦ coframePullback k (G q)` is of class `C^n` on `S`. With `G` the inverse deformation of a flow
this is the smoothness of the matrix `A_⊥^†` of the paper. The proof writes the pullback as a
fixed projection composed with `G` and with `Id - κ ⊗ κ / |κ|²` for `κ = (G q)ᵀ k`, which is
smooth in `q` because `κ` does not vanish. -/
theorem contDiffOn_coframePullback (k : Vec3) {G : P → Vec3 →L[ℝ] Vec3}
    {S : Set P} {n : ℕ∞ω} (hG : ContDiffOn ℝ n G S)
    (hκ₀ : ∀ q ∈ S, (G q).adjoint k ≠ 0) :
    ContDiffOn ℝ n (fun q => coframePullback k (G q)) S := by
  let κ (q : P) := (G q).adjoint k
  let adj : (Vec3 →L[ℝ] Vec3) ≃ₗᵢ[ℝ] (Vec3 →L[ℝ] Vec3) := ContinuousLinearMap.adjoint
  have hκ : ContDiffOn ℝ n κ S :=
    (adj.contDiff.comp_contDiffOn hG).clm_apply contDiffOn_const
  let L : Vec3 →L[ℝ] Vec3 →L[ℝ] ℝ := innerSL ℝ
  have hInner : ContDiffOn ℝ n (fun q => L (κ q)) S := L.contDiff.comp_contDiffOn hκ
  have hRank : ContDiffOn ℝ n (fun q => InnerProductSpace.rankOne ℝ (κ q) (κ q)) S :=
    (isBoundedBilinearMap_smulRight (𝕜 := ℝ) (E := Vec3) (F := Vec3)).contDiff.comp_contDiffOn
      (hInner.prodMk hκ)
  have hNormSq : ContDiffOn ℝ n (fun q => ‖κ q‖ ^ 2) S := hκ.norm_sq ℝ
  have hInv : ContDiffOn ℝ n (fun q => (‖κ q‖ ^ 2)⁻¹) S :=
    hNormSq.inv fun q hq => pow_ne_zero 2 (norm_ne_zero_iff.mpr (hκ₀ q hq))
  have hProj : ContDiffOn ℝ n (fun q => oscillatoryTransverseProjection (κ q)) S :=
    contDiffOn_const.sub (hInv.smul hRank)
  exact (contDiffOn_const (c := (transversePlane k).orthogonalProjectionOnto)).clm_comp
    (hG.clm_comp hProj)

end TorusEuler.LocalizedAmplitude
