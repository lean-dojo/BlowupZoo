/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.NavierStokes.Nonuniqueness.PhysicalEnergyClass
public import Upstream.PDEAtlas.Fluid.NavierStokes.Nonuniqueness.Localized.PhysicalMomentum

/-!
# Gradient bounds of the physical velocity

## Motivation

Hou, Wang and Yang (arXiv:2509.25116v3, p. 20) show that the gradient of the solution is square
integrable in space and time on `(0, 1]`: two parts of their splitting have gradients of `L²`
norm `t^{-1/4}` times a bounded factor, and the third is the heat flow of `u_loc`. PDEAtlas
proves `‖Du(t)‖_{L²} ≤ A t^{-1/4} + B` for its family. Does the bound hold for every
localization and every correction?

## The idea

Yes. The derivative of the slice `u(t)` is the sum of the derivatives of its three parts
`ũ + u_cut + u_cor`. The profile part and the correction part are dilations `a X(a ·)` with
`a = t^{-1/2}`, and `‖D(a X(a ·))‖_{L²} = a^{1/2} ‖DX‖_{L²}` on `ℝ³`. So they contribute
`t^{-1/4} ‖DŨ‖_{L²}` and `t^{-1/4} ‖DU_cor(log t)‖_{L²}`. The last norm is at most a constant
times the norm of `U_cor(τ)` in vector `H³`, which is bounded on `τ ≤ 0`. No decay as
`τ → -∞` is used. The cutoff part has `Du_cut = -e^{tΔ} Dw`, and the heat flow is bounded on
`L²` uniformly in `t`, so `‖Du_cut(t)‖_{L²} ≤ C ‖Dw‖_{L²}` for all `t > 0`. Squaring gives
`‖Du(t)‖²_{L²} ≤ 2A² t^{-1/2} + 2B²`, which is integrable on `(0, 1]`. The squared norm is
measurable in `t` because `u` is smooth on `(0, 1) × ℝ³`. The paper splits `u` into
`e^{tΔ} u_loc`, `t^{-1/2} V(x / √t)` and `u_cor`. The splitting here is that of the ansatz.

## Main results

All for **all** localizations `L` of the far field of an unstable profile.

* `exists_toReal_eLpNorm_fderiv_correctionField_le` (**all** corrections): there is `M` with
  `DU_cor(τ)` in `L²` and `‖DU_cor(τ)‖_{L²} ≤ M` for all `τ ≤ 0`.
* `exists_toReal_eLpNorm_fderiv_physicalCutoffField_le` (**all** localizations): there is `B`
  with `‖Du_cut(t)‖_{L²} ≤ B` for all `t > 0`.
* `physicalCorrectionField_eq_dilateField` (**all** paths, all `t > 0`): the correction part is
  the dilation of the correction field.
* `exists_toReal_eLpNorm_fderiv_velocitySlice_le` (**all** corrections): there are `A`, `B`
  with `‖Du(t)‖_{L²} ≤ A t^{-1/4} + B` for all `0 < t ≤ 1`.
* `integrableOn_sq_eLpNorm_fderiv_velocitySlice_physicalVelocity` (**all** corrections):
  `t ↦ ‖Du(t)‖²_{L²}` is integrable on `(0, 1]`.

## Relations

These are the general form of PDEAtlas's theorems of the same names. The proofs are those of
PDEAtlas, with its remainder replaced by the remainder of `L` and its path replaced by `U_cor`.
The bound `norm_ancientLift_ancientCorrection_le` of PDEAtlas is replaced by the boundedness
of a correction. PDEAtlas's objects are the case `UnstableProfile.explicitLocalization` and
the path `ancientLift η (ancientCorrection D R s)`. Uses PDEAtlas's
`toReal_eLpNorm_fderiv_dilateField` and `eLpNorm_iteratedFDeriv_gaussianFlow_le`, and
`fderiv_velocitySlice_physicalVelocity` and `physical_time_regularity` of this folder. Used by
`PhysicalSolution`.

## What stays open

The constants are not computed. The other bounds of the energy class, and the class itself,
are in `PhysicalSolution`. The energy equality of the paper is not in this folder: it is
`NavierStokes.Nonuniqueness.Exact.energy_equality` (`Exact/Leray/Conclusion.lean`).
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology SobolevSpace SobolevSpace.GraphSpace
open HeatEquation.WholeSpace IncompressibleFlow PDE.Common PDE.Analysis.Evolution
open scoped NNReal ENNReal Sobolev

namespace NavierStokes.Nonuniqueness.UnstableProfile.Localization

set_option linter.missingDocs true

variable {D : UnstableProfile} {L : D.Localization} {Uc : ℝ → VectorH 3 3}

/-! ### The gradient of the correction field -/

/-- **The derivative of the correction field is bounded in `L²`.** For every correction there
is `M` with `‖DU_cor(τ)‖_{L²} ≤ M` for every `τ ≤ 0`. -/
theorem exists_toReal_eLpNorm_fderiv_correctionField_le (hUc : L.IsCorrection Uc) :
    ∃ M : ℝ, ∀ τ ≤ 0, MemLp (fderiv ℝ (correctionField Uc τ)) 2 volume ∧
      (eLpNorm (fderiv ℝ (correctionField Uc τ)) 2 volume).toReal ≤ M := by
  obtain ⟨Mb, hMb⟩ := hUc.bounded
  have hm2 : (3 : ℝ) < 2 * ((2 : ℕ) : ℝ) := by norm_num
  have hk := three_lt_two_mul_succ_sub_one hm2
  set G : W^{2 + 1,2}(ℝ^3) →L[ℝ] WholeSpaceL2 3 :=
    (wkpGradientCLM (n := 3) (p := 2) (Ω := univ)).comp
      (lowerOrderCLM (n := 3) (p := 2) (Ω := univ) (by norm_num : 1 ≤ 2 + 1))
  refine ⟨3 * (3 * (‖G‖ * Mb)), fun τ hτ ↦ ?_⟩
  set W := Uc τ
  have hW : ‖W‖ ≤ Mb := hMb τ hτ
  have hK := correctionField_eq_classicalRepresentative (isCorrectionLift_two hUc hm2) hτ
  have hKs := contDiff_correctionField hUc hτ
  set f : Fin 3 → ℝ^3 → ℝ := fun j ↦ classicalRepresentativeCLM hk (W j)
  have hf (j : Fin 3) : ContDiff ℝ 1 (f j) :=
    contDiff_classicalRepresentativeCLM hk (by norm_num) (W j)
  have hG (j : Fin 3) : ∀ᵐ x ∂volume, ∀ i : Fin 3, (G (W j) x) i = PDE.partialDeriv i (f j) x := by
    refine wkpGradientCLM_ae_eq_partialDeriv _ (hf j) ?_
    change f j =ᵐ[volume] baseRepresentative (lowerOrderCLM (n := 3) (p := 2) (Ω := univ)
      (by norm_num : 1 ≤ 2 + 1) (W j))
    rw [baseRepresentative_lowerOrderCLM]
    exact classicalRepresentativeCLM_ae hk (W j)
  -- each partial derivative is a Euclidean tuple of gradient coordinates
  have hpart (i : Fin 3) : (∂[i] (correctionField Uc τ)) =ᵐ[volume]
      Lp.euclideanTuple (fun j ↦ l2Coordinate i (G (W j))) := by
    have h₁ := Lp.euclideanTuple_apply_ae (fun j ↦ l2Coordinate i (G (W j)))
    have h₂ := ae_all_iff.mpr fun j ↦ l2Coordinate_ae i (G (W j))
    simp only [domainMeasure, Measure.restrict_univ] at h₁ h₂
    filter_upwards [h₁, h₂, ae_all_iff.mpr hG] with x e₁ e₂ e₃
    refine PiLp.ext fun j ↦ ?_
    rw [e₁ j, e₂ j, e₃ j i, PDE.partialDeriv_apply i j ((hKs.differentiable (by simp)) x), hK]
  have hnorm (i : Fin 3) : (eLpNorm (∂[i] (correctionField Uc τ)) 2 volume).toReal ≤
      3 * (‖G‖ * Mb) := by
    rw [eLpNorm_congr_ae (hpart i)]
    have h := (Lp.norm_euclideanTuple_le (fun j ↦ l2Coordinate i (G (W j))))
    rw [Lp.norm_def] at h
    simp only [domainMeasure, Measure.restrict_univ] at h
    refine h.trans ?_
    calc ∑ j : Fin 3, ‖l2Coordinate i (G (W j))‖ ≤ ∑ _j : Fin 3, ‖G‖ * Mb :=
          Finset.sum_le_sum fun j _ ↦ (norm_l2Coordinate_le i _).trans ((G.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le W j).trans hW) G.opNorm_nonneg))
      _ = 3 * (‖G‖ * Mb) := by simp
  have hmem (i : Fin 3) : MemLp (∂[i] (correctionField Uc τ)) 2 volume := by
    have h := Lp.memLp (Lp.euclideanTuple (fun j ↦ l2Coordinate i (G (W j))))
    simp only [domainMeasure, Measure.restrict_univ] at h
    exact h.ae_eq (hpart i).symm
  have hC1 : ContDiff ℝ 1 (correctionField Uc τ) := hKs.of_le (by simp)
  refine ⟨PDE.memLp_fderiv_of_memLp_partialDeriv hC1 hmem, ?_⟩
  refine (PDE.toReal_eLpNorm_fderiv_le_sum hC1 one_le_two hmem).trans ?_
  calc ∑ i : Fin 3, (eLpNorm (∂[i] (correctionField Uc τ)) 2 volume).toReal
      ≤ ∑ _i : Fin 3, 3 * (‖G‖ * Mb) := Finset.sum_le_sum fun i _ ↦ hnorm i
    _ = 3 * (3 * (‖G‖ * Mb)) := by simp

/-- **The derivative of the cutoff part is bounded in `L²`** uniformly in `t > 0`. -/
theorem exists_toReal_eLpNorm_fderiv_physicalCutoffField_le :
    ∃ B : ℝ, ∀ t > 0, (eLpNorm (fderiv ℝ (physicalCutoffField L t)) 2 volume).toReal ≤ B := by
  set W := L.remainder
  obtain ⟨C, hCtop, hC⟩ := eLpNorm_iteratedFDeriv_gaussianFlow_le (n := 3) (E := ℝ^3) 0
    (p := 2) one_le_two le_rfl
  refine ⟨∑ i : Fin 3, C.toReal * (eLpNorm (∂[i] W) 2 volume).toReal, fun t ht ↦ ?_⟩
  have hW (i : Fin 3) := memLp_partialDeriv_localizationRemainder (L := L) i
  have hmem (i : Fin 3) : MemLp (∂[i] (physicalCutoffField L t)) 2 volume := by
    rw [partialDeriv_physicalCutoffField ht]
    exact (memLp_gaussianFlow ht one_le_two le_rfl (hW i)).neg
  refine (PDE.toReal_eLpNorm_fderiv_le_sum ((contDiff_physicalCutoffField t).of_le (by simp))
    one_le_two hmem).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hG := memLp_gaussianFlow ht one_le_two le_rfl (hW i)
  have h₀ : eLpNorm (gaussianFlow t (∂[i] W)) 2 volume =
      eLpNorm (iteratedFDeriv ℝ 0 (gaussianFlow t (∂[i] W))) 2 volume := by
    refine eLpNorm_congr_norm_ae hG.aestronglyMeasurable ?_
      (Eventually.of_forall fun x ↦ by rw [norm_iteratedFDeriv_zero])
    exact (memLp_iteratedFDeriv_gaussianFlow ht one_le_two le_rfl (hW i) 0).aestronglyMeasurable
  have hb := hC ht (hW i)
  rw [← h₀] at hb
  simp only [CharP.cast_eq_zero, zero_div, neg_zero, sub_self, mul_zero,
    Real.rpow_zero, ENNReal.ofReal_one, mul_one] at hb
  rw [partialDeriv_physicalCutoffField ht, eLpNorm_neg]
  calc (eLpNorm (gaussianFlow t (∂[i] W)) 2 volume).toReal
      ≤ (C * eLpNorm (∂[i] W) 2 volume).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top hCtop (hW i).eLpNorm_ne_top) hb
    _ = C.toReal * (eLpNorm (∂[i] W) 2 volume).toReal := ENNReal.toReal_mul

/-- The correction part of the physical velocity is the dilation of the correction field. -/
theorem physicalCorrectionField_eq_dilateField {t : ℝ} (ht : 0 < t) :
    physicalCorrectionField Uc t =
      dilateField (physicalFactor (Real.log t)) (correctionField Uc (Real.log t)) := by
  funext x
  rw [physicalCorrectionField, dilateField, physicalFactor_log ht]

/-- **The `L²` bound of the derivative of the velocity slices.** For every correction there are
constants `A`, `B` with `‖Du(t)‖_{L²} ≤ A t^{-1/4} + B` on `(0, 1]`. -/
theorem exists_toReal_eLpNorm_fderiv_velocitySlice_le (hUc : L.IsCorrection Uc) :
    ∃ A B : ℝ, ∀ t ∈ Ioc (0 : ℝ) 1,
      (eLpNorm (fderiv ℝ (velocitySlice (physicalVelocity L Uc) t)) 2 volume).toReal ≤
        A * t ^ (-(1 / 4) : ℝ) + B := by
  obtain ⟨M, hM⟩ := exists_toReal_eLpNorm_fderiv_correctionField_le hUc
  obtain ⟨B, hB⟩ := exists_toReal_eLpNorm_fderiv_physicalCutoffField_le (L := L)
  refine ⟨(eLpNorm (fderiv ℝ D.U) 2 volume).toReal + M, B, fun t ht ↦ ?_⟩
  have hτ : Real.log t ≤ 0 := Real.log_nonpos ht.1.le ht.2
  have ha : 0 < physicalFactor (Real.log t) := physicalFactor_pos _
  have hP := memLp_fderiv_physicalProfileField (D := D) t
  have hC := memLp_fderiv_physicalCutoffField (L := L) ht.1
  have hK := memLp_fderiv_physicalCorrectionField hUc ht.1 ht.2
  have hmeas : AEStronglyMeasurable (fderiv ℝ (velocitySlice (physicalVelocity L Uc) t)) volume :=
    ((contDiff_velocitySlice_physicalVelocity hUc ht.1 ht.2).continuous_fderiv
      (by simp)).aestronglyMeasurable
  have hsplit := fderiv_velocitySlice_physicalVelocity hUc ht.1 ht.2
  have h₁ : eLpNorm (fderiv ℝ (velocitySlice (physicalVelocity L Uc) t)) 2 volume ≤
      eLpNorm (fun x ↦ (‖fderiv ℝ (physicalProfileField D t) x‖ +
        ‖fderiv ℝ (physicalCutoffField L t) x‖) +
          ‖fderiv ℝ (physicalCorrectionField Uc t) x‖) 2 volume := by
    refine eLpNorm_mono_real hmeas fun x ↦ ?_
    rw [hsplit, Pi.add_apply, Pi.add_apply]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have h₂ : eLpNorm (fun x ↦ (‖fderiv ℝ (physicalProfileField D t) x‖ +
        ‖fderiv ℝ (physicalCutoffField L t) x‖) +
          ‖fderiv ℝ (physicalCorrectionField Uc t) x‖) 2 volume ≤
      (eLpNorm (fun x ↦ ‖fderiv ℝ (physicalProfileField D t) x‖) 2 volume +
        eLpNorm (fun x ↦ ‖fderiv ℝ (physicalCutoffField L t) x‖) 2 volume) +
          eLpNorm (fun x ↦ ‖fderiv ℝ (physicalCorrectionField Uc t) x‖) 2 volume :=
    (eLpNorm_add_le (μ := volume) (p := 2) one_le_two).trans
      (add_le_add (eLpNorm_add_le (μ := volume) (p := 2) one_le_two) le_rfl)
  rw [eLpNorm_norm _ hP.aestronglyMeasurable, eLpNorm_norm _ hC.aestronglyMeasurable,
    eLpNorm_norm _ hK.aestronglyMeasurable] at h₂
  have hfin := ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hP.eLpNorm_ne_top,
    hC.eLpNorm_ne_top⟩, hK.eLpNorm_ne_top⟩
  refine (ENNReal.toReal_mono hfin (h₁.trans h₂)).trans ?_
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hP.eLpNorm_ne_top, hC.eLpNorm_ne_top⟩)
    hK.eLpNorm_ne_top, ENNReal.toReal_add hP.eLpNorm_ne_top hC.eLpNorm_ne_top]
  have eP : (eLpNorm (fderiv ℝ (physicalProfileField D t)) 2 volume).toReal =
      t ^ (-(1 / 4) : ℝ) * (eLpNorm (fderiv ℝ D.U) 2 volume).toReal := by
    rw [physicalProfileField, toReal_eLpNorm_fderiv_dilateField D.contDiff_U ha,
      physicalFactor_log_rpow_half ht.1]
  have eK : (eLpNorm (fderiv ℝ (physicalCorrectionField Uc t)) 2 volume).toReal ≤
      t ^ (-(1 / 4) : ℝ) * M := by
    rw [physicalCorrectionField_eq_dilateField ht.1,
      toReal_eLpNorm_fderiv_dilateField (contDiff_correctionField hUc hτ) ha,
      physicalFactor_log_rpow_half ht.1]
    exact mul_le_mul_of_nonneg_left (hM _ hτ).2 (Real.rpow_nonneg ht.1.le _)
  rw [eP]
  have hCt := hB t ht.1
  nlinarith [eK, hCt]

/-- For every correction, the squared `L²` norm of the derivative of the velocity slices is
integrable on `(0, 1]`. -/
theorem integrableOn_sq_eLpNorm_fderiv_velocitySlice_physicalVelocity (hUc : L.IsCorrection Uc) :
    IntegrableOn (fun t ↦ (eLpNorm (fderiv ℝ (velocitySlice (physicalVelocity L Uc) t)) 2
      volume).toReal ^ 2) (Ioc 0 1) := by
  obtain ⟨A, B, hAB⟩ := exists_toReal_eLpNorm_fderiv_velocitySlice_le hUc
  have hmeas := aestronglyMeasurable_sq_eLpNorm_fderiv_velocitySlice (T := 1)
    (u := physicalVelocity L Uc) fun z hz ↦
      ((physical_time_regularity L Uc hUc).2 z hz).of_le (by simp)
  have hint : IntegrableOn (fun t : ℝ ↦ 2 * A ^ 2 * t ^ (-(1 / 2) : ℝ) + 2 * B ^ 2) (Ioc 0 1) := by
    refine Integrable.add (Integrable.const_mul ?_ _) (integrableOn_const (by simp))
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  refine Integrable.mono' hint hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h := hAB t ht
  have h0 : 0 ≤ (eLpNorm (fderiv ℝ (velocitySlice (physicalVelocity L Uc) t)) 2 volume).toReal :=
    ENNReal.toReal_nonneg
  have hq : (t ^ (-(1 / 4) : ℝ)) ^ 2 = t ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.1.le]
    norm_num
  calc (eLpNorm (fderiv ℝ (velocitySlice (physicalVelocity L Uc) t)) 2 volume).toReal ^ 2
      ≤ (A * t ^ (-(1 / 4) : ℝ) + B) ^ 2 := pow_le_pow_left₀ h0 h 2
    _ ≤ 2 * A ^ 2 * t ^ (-(1 / 2) : ℝ) + 2 * B ^ 2 := by
        rw [← hq]
        nlinarith [sq_nonneg (A * t ^ (-(1 / 4) : ℝ) - B)]

end NavierStokes.Nonuniqueness.UnstableProfile.Localization
