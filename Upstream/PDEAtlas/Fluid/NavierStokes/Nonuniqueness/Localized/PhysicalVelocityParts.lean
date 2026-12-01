/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.NavierStokes.Nonuniqueness.PhysicalVelocityParts
public import Upstream.PDEAtlas.Fluid.NavierStokes.Nonuniqueness.Localized.PhysicalCutoffSmoothness

/-!
# The three parts of the physical velocity

## Motivation

Hou, Wang and Yang (arXiv:2509.25116v3, p. 16) write the solution as `u = ũ + u_cut + u_cor`.
PDEAtlas proves for its family that at each time `0 < t ≤ 1` the three parts are smooth and
divergence free and have a square-integrable derivative, so that the slice `u(t)` has these
properties. Do the parts have them for every localization and every correction?

## The idea

Yes. The profile part `ũ = a Ũ(a ·)`, `a = t^{-1/2}`, does not depend on the cutoff, and
PDEAtlas treats it. The cutoff part is `u_cut = -e^{tΔ} w`. The heat flow commutes with the
derivatives of a smooth field whose derivatives are bounded, so `∂ᵢ u_cut = -e^{tΔ} ∂ᵢ w`. The
remainder has symbol decay of order `-1`, so `∂ᵢ w` is square integrable, and the heat flow
keeps it in `L²`. The divergence of `w` vanishes at every point, so that of `u_cut` does. The
correction part `u_cor = a U_cor(log t, a ·)` is smooth. Almost everywhere its components and
their first derivatives are those of the physical correction in vector `Hᵐ⁺¹`, so its
derivative is square integrable. The physical correction is fixed by the Leray projection. So
`u_cor` is divergence free in distributions, and for a smooth field this gives zero divergence
at every point.

## Main results

All for **all** localizations `L` of the far field of an unstable profile.

* `physicalCutoffField`, `physicalCorrectionField` (definitions): `u_cut(t)` and `u_cor(t)` as
  functions of `x`.
* `physicalCutoffField_eq`, `velocitySlice_physicalVelocity_eq_add` (**all** paths, all `t > 0`):
  `u_cut(t) = -e^{tΔ} w` and `u(t) = ũ(t) + u_cut(t) + u_cor(t)`.
* `memLp_fderiv_physicalCutoffField`, `divergence_physicalCutoffField` (**all** `t > 0`): the
  derivative of `u_cut(t)` lies in `L²`, and its divergence vanishes at every point.
* `memLp_fderiv_physicalCorrectionField`, `divergence_physicalCorrectionField` (**all**
  corrections, all `0 < t ≤ 1`): the same for `u_cor(t)`.
* `contDiff_velocitySlice_physicalVelocity`, `memLp_fderiv_velocitySlice_physicalVelocity`,
  `divergence_velocitySlice_physicalVelocity` (**all** corrections, all `0 < t ≤ 1`): `u(t)` is
  smooth, its derivative lies in `L²`, and its divergence vanishes at every point.

## Relations

These are the general form of PDEAtlas's theorems of the same names. The proofs are those of
PDEAtlas, with its remainder replaced by the remainder of `L` and its path replaced by `U_cor`.
PDEAtlas's objects are the case `UnstableProfile.explicitLocalization` and the path
`ancientLift η (ancientCorrection D R s)`, which `AncientFamily` of this folder treats. Uses
PDEAtlas's `physicalProfileField`, `memLp_fderiv_physicalProfileField`,
`divergence_physicalProfileField` and `partialDeriv_gaussianFlow_eq`, and
`Localization.divergence_remainder` and `leraySobolev_physicalCorrection` of this folder. Used
by `PhysicalLerayForm`, `PhysicalMomentum`, `PhysicalEnergyClass` and `PhysicalSolution`.

## What stays open

The statements are for one time `t`. How the `L²` norm of the derivative depends on `t` is
proved in `PhysicalEnergyClass`. Nothing is proved for the correction part at `t > 1`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology SobolevSpace SobolevSpace.GraphSpace
open HeatEquation.WholeSpace IncompressibleFlow PDE.Common
open scoped NNReal ENNReal Sobolev

namespace NavierStokes.Nonuniqueness.UnstableProfile.Localization

set_option linter.missingDocs true

variable {D : UnstableProfile} (L : D.Localization) (Uc : ℝ → VectorH 3 3)

/-- The cutoff part `-e^{tΔ} w` of the physical velocity at time `t > 0`. -/
def physicalCutoffField (t : ℝ) : ℝ^3 → ℝ^3 :=
  dilateField (physicalFactor (Real.log t)) (cutoffFieldFn L (Real.log t))

/-- The correction part `t^{-1/2} U_cor(log t, x / √t)` of the physical velocity at time `t`. -/
def physicalCorrectionField (t : ℝ) (x : ℝ^3) : ℝ^3 :=
  (Real.sqrt t)⁻¹ • correctionField Uc (Real.log t) ((Real.sqrt t)⁻¹ • x)

variable {L Uc}

/-- At a positive time the cutoff part is the heat flow `-e^{tΔ} w` of the remainder. -/
theorem physicalCutoffField_eq {t : ℝ} (ht : 0 < t) :
    physicalCutoffField L t = -gaussianFlow t L.remainder :=
  funext fun x ↦ L.dilateField_cutoffFieldFn ht x

/-- At a positive time the slice of the physical velocity is the sum of its three parts. -/
theorem velocitySlice_physicalVelocity_eq_add {t : ℝ} (ht : 0 < t) :
    velocitySlice (physicalVelocity L Uc) t = physicalProfileField D t +
      physicalCutoffField L t + physicalCorrectionField Uc t := by
  funext x
  rw [velocitySlice, physicalVelocity_timeSpaceCons_eq L Uc ht x, Pi.add_apply, Pi.add_apply,
    physicalCutoffField, L.dilateField_cutoffFieldFn ht x, physicalProfileField, dilateField,
    physicalFactor_log ht, physicalCorrectionField, sub_eq_add_neg]

/-- The cutoff part of the physical velocity is smooth. -/
theorem contDiff_physicalCutoffField (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (physicalCutoffField L t) :=
  contDiff_dilateField _ (contDiff_cutoffFieldFn L _)

/-- For every correction and `0 < t ≤ 1` the slice of the physical velocity is smooth. -/
theorem contDiff_velocitySlice_physicalVelocity (hUc : L.IsCorrection Uc) {t : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) :
    ContDiff ℝ (⊤ : ℕ∞) (velocitySlice (physicalVelocity L Uc) t) := by
  rw [velocitySlice_physicalVelocity_eq_add ht]
  exact ((contDiff_physicalProfileField t).add (contDiff_physicalCutoffField t)).add
    (contDiff_physicalCorrectionField hUc ht ht1)

/-- For every correction and `0 < t ≤ 1`, the components of the physical correction in vector
`Hᵐ⁺¹` are the correction part of the physical velocity almost everywhere. -/
theorem baseRepresentative_physicalCorrection_ae (hUc : L.IsCorrection Uc) {m : ℕ} (hm :
    (3 : ℝ) < 2 * m) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (j : Fin 3) :
    baseRepresentative (physicalCorrection L Uc m hm t j) =ᵐ[volume]
      fun x ↦ physicalCorrectionField Uc t x j := by
  have h := classicalRepresentativeCLM_ae (three_lt_two_mul_succ_sub_one hm)
    (physicalCorrection L Uc m hm t j)
  rw [classicalRepresentativeCLM_physicalCorrection hUc hm ht ht1 j] at h
  exact h.symm

/-- For every correction and `0 < t ≤ 1`, the weak derivatives of the physical correction are
the classical derivatives of the correction part of the physical velocity almost everywhere. -/
theorem baseRepresentative_partialDerivCLM_physicalCorrection_ae (hUc : L.IsCorrection Uc) {m : ℕ}
    (hm : (3 : ℝ) < 2 * m) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (i j : Fin 3) :
    baseRepresentative (partialDerivCLM (k := m + 1) i
        (physicalCorrection L Uc (m + 1) (three_lt_two_mul_succ hm) t j)) =ᵐ[volume]
      fun x ↦ fderiv ℝ (physicalCorrectionField Uc t) x (EuclideanSpace.single i 1) j := by
  have hm' := three_lt_two_mul_succ hm
  have hk := three_lt_two_mul_succ_sub_one hm'
  have hlow := three_lt_two_mul_succ_sub_one hm
  have h := classicalRepresentativeCLM_ae hlow
    (partialDerivCLM i (physicalCorrection L Uc (m + 1) hm' t j))
  rw [← PDE.Hyperbolic.NonlinearWave.Cauchy.partialDeriv_classicalRepresentative hk hlow i,
    classicalRepresentativeCLM_physicalCorrection hUc hm' ht ht1 j] at h
  refine h.symm.trans (Eventually.of_forall fun x ↦ ?_)
  have hd : DifferentiableAt ℝ (physicalCorrectionField Uc t) x :=
    ((contDiff_physicalCorrectionField hUc ht ht1).differentiable (by simp)) x
  exact (PDE.partialDeriv_apply i j hd).symm

/-! ### Square-integrable derivatives -/

/-- The partial derivatives of the remainder are square integrable. -/
theorem memLp_partialDeriv_localizationRemainder (i : Fin 3) :
    MemLp (∂[i] L.remainder) 2 volume := by
  have hW := L.contDiff_remainder
  have h1 := L.hasSymbolDecay_remainder.memLp_iteratedFDeriv (μ := volume) hW 1
    (p := 2) (by
      simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat, Int.cast_neg,
        Int.cast_one, ENNReal.toReal_ofNat]
      norm_num)
  refine (PDE.memLp_fderiv_of_memLp_iteratedFDeriv_one (hW.of_le (by simp)) h1).of_le
    (PDE.contDiff_top_partialDeriv (i := i) hW).continuous.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  refine ((fderiv ℝ L.remainder x).le_opNorm _).trans ?_
  simp

/-- At positive times the partial derivatives of the cutoff part are the heat flows of the
partial derivatives of the remainder: `∂ᵢ(-e^{tΔ} w) = -e^{tΔ} ∂ᵢw`. -/
theorem partialDeriv_physicalCutoffField {t : ℝ} (ht : 0 < t) (i : Fin 3) :
    ∂[i] (physicalCutoffField L t) =
      -gaussianFlow t (∂[i] L.remainder) := by
  rw [physicalCutoffField_eq ht]
  funext x
  rw [PDE.partialDeriv_neg, Pi.neg_apply]
  exact congrArg Neg.neg (congrFun (partialDeriv_gaussianFlow_eq ht L.contDiff_remainder
    (L.exists_bound_iteratedFDeriv_remainder) i) x)

/-- The derivative of the cutoff part of the physical velocity is square integrable. -/
theorem memLp_fderiv_physicalCutoffField {t : ℝ} (ht : 0 < t) :
    MemLp (fderiv ℝ (physicalCutoffField L t)) 2 volume := by
  refine PDE.memLp_fderiv_of_memLp_partialDeriv ((contDiff_physicalCutoffField t).of_le (by simp))
    fun i ↦ ?_
  rw [partialDeriv_physicalCutoffField ht]
  exact (memLp_gaussianFlow ht one_le_two le_rfl
    (memLp_partialDeriv_localizationRemainder (D := D) i)).neg

/-- For every correction and `0 < t ≤ 1` the derivative of the correction part of the physical
velocity is square integrable. -/
theorem memLp_fderiv_physicalCorrectionField (hUc : L.IsCorrection Uc) {t : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) :
    MemLp (fderiv ℝ (physicalCorrectionField Uc t)) 2 volume := by
  have hm : (3 : ℝ) < 2 * ((2 : ℕ) : ℝ) := by norm_num
  refine PDE.memLp_fderiv_of_memLp_partialDeriv
    ((contDiff_physicalCorrectionField hUc ht ht1).of_le (by simp)) fun i ↦ ?_
  refine MemLp.of_eval_piLp fun j ↦ ?_
  have h := baseRepresentative_partialDerivCLM_physicalCorrection_ae hUc hm ht ht1 i j
  have hb := Lp.memLp (wkpBaseCoordinateCLM (partialDerivCLM (k := 2 + 1) i
    (physicalCorrection L Uc (2 + 1) (three_lt_two_mul_succ hm) t j)))
  simp only [domainMeasure, Measure.restrict_univ] at hb
  exact hb.ae_eq h

/-- For every correction and `0 < t ≤ 1` the derivative of the slice of the physical velocity is
the sum of the derivatives of its three parts. -/
theorem fderiv_velocitySlice_physicalVelocity (hUc : L.IsCorrection Uc) {t : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) :
    fderiv ℝ (velocitySlice (physicalVelocity L Uc) t) =
      fderiv ℝ (physicalProfileField D t) + fderiv ℝ (physicalCutoffField L t) +
        fderiv ℝ (physicalCorrectionField Uc t) := by
  have hP := (contDiff_physicalProfileField (D := D) t).differentiable (by simp)
  have hC := (contDiff_physicalCutoffField (D := D) (L := L) t).differentiable (by simp)
  have hK : Differentiable ℝ (physicalCorrectionField Uc t) :=
    (contDiff_physicalCorrectionField hUc ht ht1).differentiable (by simp)
  funext x
  rw [velocitySlice_physicalVelocity_eq_add ht, fderiv_add ((hP x).add (hC x)) (hK x),
    fderiv_add (hP x) (hC x)]
  rfl

/-- For every correction and `0 < t ≤ 1` the derivative of the slice of the physical velocity is
square integrable. -/
theorem memLp_fderiv_velocitySlice_physicalVelocity (hUc : L.IsCorrection Uc) {t : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) :
    MemLp (fderiv ℝ (velocitySlice (physicalVelocity L Uc) t)) 2 volume := by
  rw [fderiv_velocitySlice_physicalVelocity hUc ht ht1]
  exact ((memLp_fderiv_physicalProfileField t).add (memLp_fderiv_physicalCutoffField ht)).add
    (memLp_fderiv_physicalCorrectionField hUc ht ht1)

/-! ### Divergence-freeness -/

/-- At positive times the cutoff part of the physical velocity is divergence free. -/
theorem divergence_physicalCutoffField {t : ℝ} (ht : 0 < t) (x : ℝ^3) :
    PDE.divergence (physicalCutoffField L t) x = 0 := by
  set W := L.remainder with hWdef
  have hW := L.contDiff_remainder
  have hW4 := L.memLp_four_remainder
  have hWi (i : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ W y i) :=
    (EuclideanSpace.proj i : ℝ^3 →L[ℝ] ℝ).contDiff.comp hW
  have hbi (i : Fin 3) : ∀ m : ℕ, ∃ M, ∀ x, ‖iteratedFDeriv ℝ m (fun y ↦ W y i) x‖ ≤ M :=
    fun m ↦ by
      obtain ⟨M, hM⟩ := L.exists_bound_iteratedFDeriv_remainder m
      exact ⟨M, fun x ↦ (PDE.norm_iteratedFDeriv_component_le hW i m x).trans (hM x)⟩
  have hcomp (i : Fin 3) : (fun y ↦ physicalCutoffField L t y i) =
      fun y ↦ -gaussianFlow t (fun z ↦ W z i) y := by
    funext y
    rw [physicalCutoffField_eq ht, Pi.neg_apply, PiLp.neg_apply,
      gaussianFlow_component t (by norm_num) hW4 y i]
  have hterm (i : Fin 3) : ∂[i] (fun y ↦ physicalCutoffField L t y i) x =
      -gaussianFlow t (∂[i] (fun z ↦ W z i)) x := by
    rw [hcomp i, show (fun y ↦ -gaussianFlow t (fun z ↦ W z i) y) =
      -gaussianFlow t (fun z ↦ W z i) from rfl, PDE.partialDeriv_neg]
    exact congrArg Neg.neg (congrFun (partialDeriv_gaussianFlow_eq ht (hWi i) (hbi i) i) x)
  have hdc (i : Fin 3) : Continuous (∂[i] (fun z ↦ W z i)) :=
    (PDE.contDiff_top_partialDeriv (i := i) (hWi i)).continuous
  have hdb (i : Fin 3) : ∃ M, ∀ y, ‖(∂[i] (fun z ↦ W z i)) y‖ ≤ M := by
    obtain ⟨M, hM⟩ := hbi i 1
    refine ⟨M, fun y ↦ ((fderiv ℝ (fun z ↦ W z i) y).le_opNorm _).trans ?_⟩
    simpa [norm_iteratedFDeriv_one] using hM y
  have hdivW : (fun y ↦ ∑ i : Fin 3, (∂[i] (fun z ↦ W z i)) y) = fun _ ↦ 0 := by
    funext y
    exact L.divergence_remainder y
  unfold PDE.divergence
  simp_rw [hterm]
  rw [Finset.sum_neg_distrib, ← gaussianFlow_finsetSum ht Finset.univ hdc hdb x, hdivW,
    gaussianFlow_apply ht]
  simp

/-- For every correction and `0 < t ≤ 1` the correction part of the physical velocity is
divergence free. -/
theorem divergence_physicalCorrectionField (hUc : L.IsCorrection Uc) {t : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) (x : ℝ^3) :
    PDE.divergence (physicalCorrectionField Uc t) x = 0 := by
  have hm : (3 : ℝ) < 2 * ((2 : ℕ) : ℝ) := by norm_num
  set V := physicalCorrection L Uc 2 hm t
  have hrow : lerayProjection 3 (l2SobolevRow (baseIndex 3 (2 + 1)) V) =
      l2SobolevRow (baseIndex 3 (2 + 1)) V := by
    rw [← l2SobolevRow_leraySobolev, leraySobolev_physicalCorrection hUc hm ht ht1]
  have hsol : l2SobolevRow (baseIndex 3 (2 + 1)) V ∈ l2Solenoidal 3 :=
    hrow ▸ lerayProjection_mem 3 _
  have hdd := (mem_l2Solenoidal_iff_distributionallyDivergenceFree _).mp hsol
  have hae : (fun y ↦ l2SobolevRow (baseIndex 3 (2 + 1)) V y) =ᵐ[volume]
      physicalCorrectionField Uc t := by
    have h := Lp.euclideanTuple_apply_ae (fun j ↦ wkpCoordinateCLM (baseIndex 3 (2 + 1)) (V j))
    simp only [domainMeasure, Measure.restrict_univ] at h
    filter_upwards [h, ae_all_iff.mpr fun j ↦
      baseRepresentative_physicalCorrection_ae hUc hm ht ht1 j] with y hy hb
    refine PiLp.ext fun j ↦ ?_
    rw [← hb j, l2SobolevRow_apply, hy j, wkpCoordinateCLM_apply]
    rfl
  exact (hdd.congr_ae hae).divergence_eq_zero_of_contDiffOn (n := 2) isOpen_univ
    ((contDiff_physicalCorrectionField hUc ht ht1).of_le (by simp)).contDiffOn (mem_univ x)

/-- For every correction and `0 < t ≤ 1` the slice of the physical velocity is divergence
free. -/
theorem divergence_velocitySlice_physicalVelocity (hUc : L.IsCorrection Uc) {t : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) (x : ℝ^3) :
    PDE.divergence (velocitySlice (physicalVelocity L Uc) t) x = 0 := by
  have hP := (contDiff_physicalProfileField (D := D) t).differentiable (by simp)
  have hC := (contDiff_physicalCutoffField (D := D) (L := L) t).differentiable (by simp)
  have hK : Differentiable ℝ (physicalCorrectionField Uc t) :=
    (contDiff_physicalCorrectionField hUc ht ht1).differentiable (by simp)
  have e₁ := PDE.divergence_add_of_differentiableAt
    (F := physicalProfileField D t + physicalCutoffField L t)
    (G := physicalCorrectionField Uc t) ((hP x).add (hC x)) (hK x)
  have e₂ := PDE.divergence_add_of_differentiableAt (F := physicalProfileField D t)
    (G := physicalCutoffField L t) (hP x) (hC x)
  rw [velocitySlice_physicalVelocity_eq_add ht]
  refine e₁.trans ?_
  rw [show physicalProfileField D t + physicalCutoffField L t =
    fun y ↦ physicalProfileField D t y + physicalCutoffField L t y from rfl, e₂]
  rw [divergence_physicalProfileField, divergence_physicalCutoffField ht,
    divergence_physicalCorrectionField hUc ht ht1]
  norm_num

end NavierStokes.Nonuniqueness.UnstableProfile.Localization
