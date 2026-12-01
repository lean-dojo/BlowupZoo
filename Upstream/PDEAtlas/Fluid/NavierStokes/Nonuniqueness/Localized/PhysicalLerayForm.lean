/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.NavierStokes.Nonuniqueness.PhysicalLerayForm
public import Upstream.PDEAtlas.Fluid.NavierStokes.Nonuniqueness.Localized.PhysicalPressure
public import Upstream.PDEAtlas.Fluid.NavierStokes.Nonuniqueness.Localized.SpaceTimeIntegrability

/-!
# The Leray form of the momentum equation in physical variables

## Motivation

Hou, Wang and Yang (arXiv:2509.25116v3, p. 17) choose the equation of the correction,
`∂ₜ u_cor - Δ u_cor + Π(u·∇u - ũ·∇ũ) = 0`, so that `u = ũ + u_cut + u_cor` solves the
Navier–Stokes equations. PDEAtlas verifies this for its family: the forcing `Π g` of
`∂ₜ u_cor = Δ u_cor + Π g` is `-Π(u·∇u - ũ·∇ũ)`, and the three parts add up to the Leray form
of the equation. Does this hold for every localization and every correction?

## The idea

Yes. Let `v = ũ + u_cut + u_cor` be the slice of the velocity at a time `0 < t ≤ 1`, with
`ũ = a Ũ(a ·)` and `a = t^{-1/2}`. By `physicalForcing_eq`, `physicalCutoffForcing_eq` and
`physicalCoefficient_eq`, `Π g` is minus the projection of the sum of the convections that
contain `u_cut` or `u_cor`, that is `Π g = -Π((v·∇)v - (ũ·∇)ũ)`. The profile part satisfies
`∂ₜũ - Δũ = -a³ (½ (Ũ + ξ·∇Ũ) + ΔŨ)(a ·)`. By the profile equation and the covariance of `Π`
under dilations this is `-Π((ũ·∇)ũ)`. The cutoff part solves the heat equation. So
`∂ₜv - Δv = -Π((v·∇)v)`. The slice `v` is smooth and divergence free, lies in `L⁴ ∩ L∞` and has
a square-integrable derivative, and its Riesz pressure `P` is smooth. For such a field
`Π((v·∇)v) = (v·∇)v + ∇P` almost everywhere. Both sides of the resulting identity are
continuous in `x`, so it holds at every point.

## Main results

All for **all** localizations `L` of the far field of an unstable profile and **all**
corrections `U_cor` of `L`.

* `physicalConvectionRemainder` (definition): `(v·∇)v - (ũ·∇)ũ` in vector `Hᵐ⁺¹`, as a sum of
  six convections of the cutoff field, the profile and the physical correction.
* `leraySobolev_physicalForcing` (**all** `m` with `3 < 2m`, all `0 < t ≤ 1`):
  `Π g(t) = -Π((v·∇)v - (ũ·∇)ũ)` in vector `Hᵐ⁺¹`.
* `baseRepresentative_physicalConvectionRemainder_ae` (**all** `m` with `3 < 2m`, all
  `0 < t ≤ 1`): the components of `physicalConvectionRemainder` are those of the function
  `(v·∇)v - (ũ·∇)ũ` almost everywhere.
* `physical_lerayForm` (**all** `0 < t ≤ 1`, all `x`):
  `-a³ (½ (Ũ + ξ·∇Ũ) + ΔŨ)(a x) + (Π g(t))(x) = -((v·∇)v + ∇P)(x)`.

## Relations

These are the general form of PDEAtlas's `leraySobolev_physicalForcing`,
`baseRepresentative_physicalConvectionRemainder_ae` and `physical_lerayForm`. The proofs are
those of PDEAtlas, with its remainder replaced by the remainder of `L` and its path replaced
by `U_cor`. PDEAtlas's objects are the case `UnstableProfile.explicitLocalization` and the path
`ancientLift η (ancientCorrection D R s)`, which `AncientFamily` of this folder treats. Uses
PDEAtlas's `UnstableProfile.lerayProjection_toLp_dilateField_advective` and
`lerayProjection_advective_ae_eq`, and `contDiff_rieszPressure_velocitySlice` and
`memLp_velocitySlice_physicalVelocity` of this folder. Used by `PhysicalMomentum`.

## What stays open

The time derivative of `v` does not appear in `physical_lerayForm`. It is computed in
`PhysicalMomentum`, where the momentum equation is stated.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology SobolevSpace SobolevSpace.GraphSpace
open HeatEquation.WholeSpace IncompressibleFlow PDE.Common
open NavierStokes.SobolevConvection NavierStokes.Selfsimilar
open scoped NNReal ENNReal Sobolev

namespace NavierStokes.Nonuniqueness.UnstableProfile.Localization

set_option linter.missingDocs true

variable {D : UnstableProfile} {L : D.Localization} {Uc : ℝ → VectorH 3 3}

/-! ### The projected physical forcing -/

variable (L Uc) in
/-- The convection `(v·∇)v - (ũ·∇)ũ` of the physical velocity minus that of the physical
profile, in vector `Hᵐ⁺¹`: the `L⁴` convections of the cutoff field and the profile, the
transports of the correction by the cutoff field and the profile, and the convection of the
correction. -/
def physicalConvectionRemainder (m : ℕ) (hm : (3 : ℝ) < 2 * m) (t : ℝ) : VectorH 3 (m + 1) :=
  lebesgueConvection (m + 1) (physicalCutoffSobolev L (m + 1) le_rfl t)
      (physicalCutoffSobolev L (m + 2) le_rfl t) +
    lebesgueConvection (m + 1) (physicalProfileWkFour D (m + 1) t)
      (physicalCutoffSobolev L (m + 2) le_rfl t) +
    lebesgueConvection (m + 1) (physicalCutoffSobolev L (m + 1) le_rfl t)
      (physicalProfileWkFour D (m + 2) t) +
    profileConvection (m + 1) (physicalCutoffSobolev L (m + 2) le_top t)
      (physicalCorrection L Uc (m + 1) (three_lt_two_mul_succ hm) t) +
    profileConvection (m + 1) (physicalProfileWkTop D (m + 2) t)
      (physicalCorrection L Uc (m + 1) (three_lt_two_mul_succ hm) t) +
    mixedConvection (m + 1) (three_lt_two_mul_succ hm) (physicalCorrection L Uc m hm t)
      (physicalCorrection L Uc (m + 1) (three_lt_two_mul_succ hm) t)

/-- **The projected physical forcing.** For every correction and `0 < t ≤ 1`,
`Π g(t) = -Π((v·∇)v - (ũ·∇)ũ)`. -/
theorem leraySobolev_physicalForcing (hUc : L.IsCorrection Uc)
    {m : ℕ} (hm : (3 : ℝ) < 2 * m) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    leraySobolev 3 (m + 1) (physicalForcing L Uc m hm t) =
      -leraySobolev 3 (m + 1) (physicalConvectionRemainder L Uc m hm t) := by
  rw [physicalForcing_eq hUc hm ht ht1, physicalCutoffForcing_eq ht, physicalCoefficient_eq ht]
  simp only [physicalConvectionRemainder, sub_apply, profileTransport_apply, map_add, map_sub,
    map_neg, leraySobolev_idempotent]
  abel

/-- **The components of the convection remainder.** For every correction and `0 < t ≤ 1` the
base representatives of `physicalConvectionRemainder` are the components of `(v·∇)v - (ũ·∇)ũ`,
with `v` the slice of the physical velocity and `ũ` its profile part. -/
theorem baseRepresentative_physicalConvectionRemainder_ae (hUc : L.IsCorrection Uc) {m : ℕ} (hm :
    (3 : ℝ) < 2 * m) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (j : Fin 3) :
    baseRepresentative (physicalConvectionRemainder L Uc m hm t j) =ᵐ[volume] fun x ↦
      (fderiv ℝ (velocitySlice (physicalVelocity L Uc) t) x
          (velocitySlice (physicalVelocity L Uc) t x) -
        fderiv ℝ (physicalProfileField D t) x (physicalProfileField D t x)) j := by
  set P := physicalProfileField D t with hPdef
  set C := physicalCutoffField L t with hCdef
  set K := physicalCorrectionField Uc t with hKdef
  have hP : ContDiff ℝ (⊤ : ℕ∞) P := contDiff_physicalProfileField t
  have hC : ContDiff ℝ (⊤ : ℕ∞) C := contDiff_physicalCutoffField t
  have hK : ContDiff ℝ (⊤ : ℕ∞) K := contDiff_physicalCorrectionField hUc ht ht1
  have hm' := three_lt_two_mul_succ hm
  set W₁ := physicalCorrection L Uc m hm t
  set W₂ := physicalCorrection L Uc (m + 1) hm' t
  have e₁ : baseRepresentative (lebesgueConvection (m + 1)
      (physicalCutoffSobolev L (m + 1) le_rfl t) (physicalCutoffSobolev L (m + 2) le_rfl t) j)
      =ᵐ[volume] fun x ↦ ∑ i : Fin 3, C x i * fderiv ℝ C x (EuclideanSpace.single i 1) j :=
    lebesgueConvection_vectorWkpOfContDiff_base_ae _ _ _ _ _ _ _ j
  have e₂ : baseRepresentative (lebesgueConvection (m + 1)
      (physicalProfileWkFour D (m + 1) t) (physicalCutoffSobolev L (m + 2) le_rfl t) j)
      =ᵐ[volume] fun x ↦ ∑ i : Fin 3, P x i * fderiv ℝ C x (EuclideanSpace.single i 1) j :=
    lebesgueConvection_vectorWkpOfContDiff_base_ae _ _ _ _ _ _ _ j
  have e₃ : baseRepresentative (lebesgueConvection (m + 1)
      (physicalCutoffSobolev L (m + 1) le_rfl t) (physicalProfileWkFour D (m + 2) t) j)
      =ᵐ[volume] fun x ↦ ∑ i : Fin 3, C x i * fderiv ℝ P x (EuclideanSpace.single i 1) j :=
    lebesgueConvection_vectorWkpOfContDiff_base_ae _ _ _ _ _ _ _ j
  have hW (i : Fin 3) := baseRepresentative_physicalCorrection_ae hUc hm' ht ht1 i
  have hW₁ (i : Fin 3) := baseRepresentative_physicalCorrection_ae hUc hm ht ht1 i
  have hdW (i : Fin 3) :=
    baseRepresentative_partialDerivCLM_physicalCorrection_ae hUc hm ht ht1 i j
  have hconv (V : Fin 3 → W^{m + 2,∞}(ℝ^3)) (F : ℝ^3 → ℝ^3)
      (hb : ∀ i, baseRepresentative (V i) =ᵐ[volume] fun x ↦ F x i)
      (hdb : ∀ i, baseRepresentative (partialDerivCLM i (V j)) =ᵐ[volume]
        fun x ↦ fderiv ℝ F x (EuclideanSpace.single i 1) j) :
      baseRepresentative (profileConvection (m + 1) V W₂ j) =ᵐ[volume] fun x ↦ ∑ i : Fin 3,
        (F x i * fderiv ℝ K x (EuclideanSpace.single i 1) j +
          fderiv ℝ F x (EuclideanSpace.single i 1) j * K x i) := by
    filter_upwards [profileConvection_base_ae (m + 1) V W₂ j, ae_all_iff.mpr hb,
      ae_all_iff.mpr hdb, ae_all_iff.mpr hW, ae_all_iff.mpr hdW] with x h₀ h₁ h₂ h₃ h₄
    rw [h₀]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [h₁ i, h₂ i, h₃ i, h₄ i]
  have e₄ := hconv (physicalCutoffSobolev L (m + 2) le_top t) C
    (fun i ↦ baseRepresentative_vectorWkpOfContDiff _ _ _ i)
    fun i ↦ baseRepresentative_partialDerivCLM_vectorWkpOfContDiff _ _ _ j i
  have e₅ := hconv (physicalProfileWkTop D (m + 2) t) P
    (fun i ↦ baseRepresentative_vectorWkpOfContDiff _ _ _ i)
    fun i ↦ baseRepresentative_partialDerivCLM_vectorWkpOfContDiff _ _ _ j i
  have e₆ : baseRepresentative (mixedConvection (m + 1) hm' W₁ W₂ j) =ᵐ[volume]
      fun x ↦ ∑ i : Fin 3, K x i * fderiv ℝ K x (EuclideanSpace.single i 1) j := by
    filter_upwards [mixedConvection_base_ae hm' W₁ W₂ j, ae_all_iff.mpr hW₁,
      ae_all_iff.mpr hdW] with x h₀ h₁ h₂
    rw [h₀]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [h₁ i, h₂ i]
  have hadd (U V : W^{m + 1,2}(ℝ^3)) : baseRepresentative (U + V) =ᵐ[volume]
      fun x ↦ baseRepresentative U x + baseRepresentative V x := by
    simpa only [domainMeasure, Measure.restrict_univ] using baseRepresentative_add_ae U V
  simp only [physicalConvectionRemainder, PiLp.add_apply]
  filter_upwards [hadd _ _, hadd _ _, hadd _ _, hadd _ _, hadd _ _, e₁, e₂, e₃, e₄, e₅, e₆]
    with x a₁ a₂ a₃ a₄ a₅ h₁ h₂ h₃ h₄ h₅ h₆
  rw [a₁, a₂, a₃, a₄, a₅, h₁, h₂, h₃, h₄, h₅, h₆, velocitySlice_physicalVelocity_eq_add ht]
  have hdP := (hP.differentiable (by simp)) x
  have hdC := (hC.differentiable (by simp)) x
  have hdK := (hK.differentiable (by simp)) x
  rw [fderiv_add (hdP.add hdC) hdK, fderiv_add hdP hdC, PiLp.sub_apply,
    ContinuousLinearMap.apply_eq_sum_mul_apply_single
      (fderiv ℝ P x + fderiv ℝ C x + fderiv ℝ K x) ((P + C + K) x) j,
    ContinuousLinearMap.apply_eq_sum_mul_apply_single (fderiv ℝ P x) (P x) j]
  simp only [add_apply, Pi.add_apply, PiLp.add_apply, Fin.sum_univ_three]
  ring

/-- **The Leray form of the physical equation.** For every correction and `0 < t ≤ 1`, with `v`
the slice of the physical velocity, `P` its Riesz pressure and `a = t^{-1/2}`,
`-a³ (½ (Ũ + ξ·∇Ũ) + ΔŨ)(a x) + (Π g(t))(x) = -((v·∇)v + ∇P)(x)` at every `x`, where the first
two terms are `∂ₜv - Δv` (the profile part and the projected physical forcing of the
correction; the cutoff part solves the heat equation). -/
theorem physical_lerayForm (hUc : L.IsCorrection Uc) {t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (x : ℝ^3) (j : Fin 3) :
    -(physicalFactor (Real.log t) ^ 3 * ((1 / 2 : ℝ) *
        SpectralProfile.velocityDrift D.U (physicalFactor (Real.log t) • x) j +
        PDE.laplacian D.U (physicalFactor (Real.log t) • x) j)) +
      classicalRepresentativeCLM (three_lt_two_mul_succ_sub_one
        (by norm_num : (3 : ℝ) < 2 * ((3 : ℕ) : ℝ))) (leraySobolev 3 (3 + 1)
          (physicalForcing L Uc 3 (by norm_num) t) j) x =
      -(PDE.advectiveDerivative (velocitySlice (physicalVelocity L Uc) t)
          (velocitySlice (physicalVelocity L Uc) t) x j +
        PDE.partialDeriv j (rieszPressure (velocitySlice (physicalVelocity L Uc) t)) x) := by
  have hm3 : (3 : ℝ) < 2 * ((3 : ℕ) : ℝ) := by norm_num
  have hk := three_lt_two_mul_succ_sub_one hm3
  -- the classical facts on the slice
  have hvs := contDiff_velocitySlice_physicalVelocity hUc ht ht1
  have hps := contDiff_rieszPressure_velocitySlice hUc ht ht1
  obtain ⟨hadv, hPi⟩ := lerayProjection_advective_ae_eq (hvs.of_le (by simp))
    (memLp_velocitySlice_physicalVelocity L Uc (q := 4) (by norm_num) ht)
    (memLp_velocitySlice_physicalVelocity L Uc (q := ⊤) le_top ht)
    (memLp_fderiv_velocitySlice_physicalVelocity hUc ht ht1)
    (divergence_velocitySlice_physicalVelocity hUc ht ht1) (hps.of_le (by simp))
  set a := physicalFactor (Real.log t) with hadef
  have ha : 0 < a := physicalFactor_pos _
  set v := velocitySlice (physicalVelocity L Uc) t with hvdef
  set g := physicalForcing L Uc 3 hm3 t
  set X := physicalConvectionRemainder L Uc 3 hm3 t
  -- the profile part
  have hAp : MemLp (fun x ↦ fderiv ℝ (dilateField a D.U) x (dilateField a D.U x)) 2
      (domainMeasure 3 univ) := by
    simpa only [domainMeasure, Measure.restrict_univ] using D.memLp_dilateField_advective ha.ne'
  have hFp : MemLp (fun x ↦ a ^ 3 • ((1 / 2 : ℝ) • SpectralProfile.velocityDrift D.U (a • x) +
      PDE.laplacian D.U (a • x))) 2 (domainMeasure 3 univ) := by
    simpa only [domainMeasure, Measure.restrict_univ] using D.memLp_dilate_scaling ha.ne'
  have hprof := D.lerayProjection_toLp_dilateField_advective ha hAp hFp
  -- the remainder
  have hX := ae_all_iff.mpr fun j ↦
    baseRepresentative_physicalConvectionRemainder_ae hUc hm3 ht ht1 j
  have hrow : ⇑(l2SobolevRow (baseIndex 3 (3 + 1)) X) =ᵐ[domainMeasure 3 univ] fun x ↦
      PDE.advectiveDerivative v v x - fderiv ℝ (dilateField a D.U) x (dilateField a D.U x) := by
    simp only [domainMeasure, Measure.restrict_univ]
    filter_upwards [l2SobolevRow_base_apply_ae X, hX] with x h₁ h₂
    exact PiLp.ext fun j ↦ (h₁ j).trans (h₂ j)
  have hN := (Lp.memLp _).ae_eq hrow
  have hNrow : hN.toLp _ = l2SobolevRow (baseIndex 3 (3 + 1)) X :=
    (MemLp.toLp_congr hN (Lp.memLp _) hrow.symm).trans (Lp.toLp_coeFn _ _)
  have hsplit : hadv.toLp _ = hAp.toLp _ + hN.toLp _ := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x ↦ by simp)
  have hproj : lerayProjection 3 (hadv.toLp _) =
      hFp.toLp _ + lerayProjection 3 (l2SobolevRow (baseIndex 3 (3 + 1)) X) := by
    rw [hsplit, map_add, hprof, hNrow]
  -- the forcing
  have hg : l2SobolevRow (baseIndex 3 (3 + 1)) (leraySobolev 3 (3 + 1) g) =
      -lerayProjection 3 (l2SobolevRow (baseIndex 3 (3 + 1)) X) := by
    rw [leraySobolev_physicalForcing hUc hm3 ht ht1, map_neg, l2SobolevRow_leraySobolev]
  -- the two sides as functions
  set Lt : ℝ^3 → ℝ^3 := fun x ↦ -(a ^ 3 • ((1 / 2 : ℝ) • SpectralProfile.velocityDrift D.U (a • x) +
      PDE.laplacian D.U (a • x))) + WithLp.toLp 2 fun j ↦
        classicalRepresentativeCLM hk (leraySobolev 3 (3 + 1) g j) x with hLdef
  set Rt : ℝ^3 → ℝ^3 := fun x ↦ -(PDE.advectiveDerivative v v x +
      WithLp.toLp 2 fun j ↦ PDE.partialDeriv j (rieszPressure v) x) with hRdef
  have hae : Lt =ᵐ[volume] Rt := by
    have h₁ := hFp.coeFn_toLp
    have h₂ := Lp.coeFn_add (hFp.toLp _) (lerayProjection 3 (l2SobolevRow (baseIndex 3 (3 + 1)) X))
    have h₃ := Lp.coeFn_neg (lerayProjection 3 (l2SobolevRow (baseIndex 3 (3 + 1)) X))
    simp only [domainMeasure, Measure.restrict_univ] at h₁ h₂ h₃
    filter_upwards [hPi, h₁, h₂, h₃, l2SobolevRow_base_apply_ae (leraySobolev 3 (3 + 1) g),
      ae_all_iff.mpr fun j ↦ classicalRepresentativeCLM_ae hk (leraySobolev 3 (3 + 1) g j)]
      with x e₁ e₂ e₃ e₄ e₅ e₆
    refine PiLp.ext fun j ↦ ?_
    have hc : classicalRepresentativeCLM hk (leraySobolev 3 (3 + 1) g j) x =
        -(lerayProjection 3 (l2SobolevRow (baseIndex 3 (3 + 1)) X) x) j := by
      rw [e₆ j, ← e₅ j, hg, e₄, Pi.neg_apply, PiLp.neg_apply]
    have hPix := e₁ j
    rw [hproj, e₃, Pi.add_apply, PiLp.add_apply, e₂] at hPix
    simp only [hLdef, hRdef, PiLp.add_apply, PiLp.neg_apply, hc]
    rw [← hPix]
    ring
  have hLc : Continuous Lt := by
    have hU := D.contDiff_U
    have hd : Continuous (SpectralProfile.velocityDrift D.U) :=
      hU.continuous.add ((hU.continuous_fderiv (by simp)).clm_apply continuous_id)
    have hl : Continuous (PDE.laplacian D.U) :=
      (UnstableProfile.contDiff_laplacian_of_top hU).continuous
    have h₁ : Continuous fun x ↦ a ^ 3 • ((1 / 2 : ℝ) • SpectralProfile.velocityDrift D.U (a • x) +
        PDE.laplacian D.U (a • x)) := by fun_prop
    have h₂ : Continuous fun x ↦ (WithLp.toLp 2 fun j ↦
        classicalRepresentativeCLM hk (leraySobolev 3 (3 + 1) g j) x : ℝ^3) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
        (classicalRepresentativeCLM hk (leraySobolev 3 (3 + 1) g j)).continuous)
    exact h₁.neg.add h₂
  have hRc : Continuous Rt := by
    refine (((hvs.continuous_fderiv (by simp)).clm_apply hvs.continuous).add
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_))).neg
    exact (PDE.contDiff_top_partialDeriv (i := j) hps).continuous
  have heq := (hLc.ae_eq_iff_eq volume hRc).mp hae
  simpa only [hLdef, hRdef, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] using
    congrArg (fun F : ℝ^3 → ℝ^3 ↦ F x j) heq

end NavierStokes.Nonuniqueness.UnstableProfile.Localization
