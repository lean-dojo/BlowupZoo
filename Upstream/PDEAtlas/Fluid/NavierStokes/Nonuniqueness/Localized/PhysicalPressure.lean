/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.NavierStokes.Nonuniqueness.PhysicalPressure
public import Upstream.PDEAtlas.Fluid.NavierStokes.Nonuniqueness.Localized.PhysicalCutoffSmoothness

/-!
# The pressure of the physical velocity

## Motivation

The equation of the correction of Hou, Wang and Yang (arXiv:2509.25116v3, p. 17) is written
with the Leray projection and has no pressure, but a classical solution of the Navier–Stokes
equations needs one. PDEAtlas takes the Riesz pressure `P = Σᵢⱼ RᵢRⱼ(uᵢuⱼ)` of each slice
`u(t)` of the velocity of its family and proves that it is smooth on `(0, 1) × ℝ³`. Is it
smooth for every localization and every correction?

## The idea

Yes. The velocity is a smooth path on `(0, 1)` in every `W^{k,4}`. The profile part and the
cutoff part are such paths, and the correction is a smooth path in vector `H^{k+3}`, which
embeds in `W^{k,4}`. The product is a bounded bilinear map from `W^{k,4} × W^{k,4}` to `Hᵏ`,
and the Riesz pressure operator is bounded from the products `uᵢuⱼ` in `Hᵏ` to `Hᵏ`. So the
pressure is a smooth path on `(0, 1)` in every `Hᵏ`. The Riesz pressure of a slice is the
continuous representative of its `L²` class when there is one. For `k ≥ 3` the classical
representative of the path is continuous and agrees with it almost everywhere, so the two are
equal. A `Cʳ` path in `Hʳ⁺³` has a classical representative that is `Cʳ` in `(t, x)`.

## Main results

All for **all** localizations `L` of the far field of an unstable profile.

* `physicalPressure` (definition): the Riesz pressure of `u(t)` for `t > 0`, and `0` for `t ≤ 0`.
* `physicalVelocitySobolev`, `physicalProductSobolev`, `physicalPressureSobolev` (definitions):
  at a time `t`, the velocity in `W^{k,4}`, the products `uᵢuⱼ` in `Hᵏ` and the pressure in `Hᵏ`.
* `contDiffOn_physicalVelocitySobolev`, `contDiffOn_physicalPressureSobolev` (**all**
  corrections, all `k`): these are smooth paths on `(0, 1)`.
* `baseRepresentative_physicalVelocitySobolev` (**all** corrections, all `k`, all `0 < t ≤ 1`):
  the components of the velocity path are those of `u(t)` almost everywhere.
* `rieszPressure_velocitySlice_eq`, `contDiff_rieszPressure_velocitySlice` (**all**
  corrections, all `0 < t ≤ 1`): the Riesz pressure of `u(t)` is the classical representative
  of the pressure path in `Hᵏ`, for all `k ≥ 3`, and it is smooth in `x`.
* `contDiffOn_physicalPressure`, `contDiffAt_physicalPressure` (**all** corrections, all
  points of `(0, 1) × ℝ³`): the pressure is smooth in `(t, x)`.

## Relations

The definitions and proofs are those of PDEAtlas's `physicalPressure`,
`contDiffAt_physicalPressure` and the declarations between them, with its remainder replaced by
the remainder of `L` and its path replaced by `U_cor`. PDEAtlas's objects are the case
`UnstableProfile.explicitLocalization` and the path `ancientLift η (ancientCorrection D R s)`.
For the pressure this is `physicalPressure_explicitLocalization` of `AncientFamily`. Uses
`rieszPressure`, `rieszPressureSobolev` and `l4Product`, and `physical_time_regularity` of this
folder. Used by `PhysicalLerayForm`, `PhysicalMomentum` and `PhysicalSolution`.

## What stays open

That `u` and the pressure solve the momentum equation is proved in `PhysicalMomentum`. The
integrability of the pressure in time is proved in `PhysicalSolution`. Smoothness in `(t, x)`
at `t = 1` is not proved.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology SobolevSpace SobolevSpace.GraphSpace
open HeatEquation.WholeSpace IncompressibleFlow PDE.Common
open NavierStokes.SobolevConvection
open scoped NNReal ENNReal Sobolev

namespace NavierStokes.Nonuniqueness.UnstableProfile.Localization

set_option linter.missingDocs true

variable {D : UnstableProfile} (L : D.Localization) (Uc : ℝ → VectorH 3 3)

/-- The pressure of the physical velocity: the Riesz pressure of the velocity slice at positive
times and zero at nonpositive times. -/
def physicalPressure (z : ℝ^(3 + 1)) : ℝ :=
  if 0 < z 0 then rieszPressure (velocitySlice (physicalVelocity L Uc) (z 0)) (spatialPart z)
  else 0

/-- At a positive time the physical pressure is the Riesz pressure of the velocity slice. -/
theorem physicalPressure_timeSpaceCons {t : ℝ} (ht : 0 < t) (x : ℝ^3) :
    physicalPressure L Uc (timeSpaceCons t x) =
      rieszPressure (velocitySlice (physicalVelocity L Uc) t) x := by
  rw [physicalPressure, timeSpaceCons_zero, spatialPart_timeSpaceCons, ite_eq_left ht]

/-- At a nonpositive time the physical pressure vanishes. -/
theorem physicalPressure_timeSpaceCons_of_nonpos {t : ℝ} (ht : t ≤ 0) (x : ℝ^3) :
    physicalPressure L Uc (timeSpaceCons t x) = 0 := by
  rw [physicalPressure, timeSpaceCons_zero, ite_eq_right ht.not_gt]

/-- The physical velocity at time `t` in `W^{k,4}(ℝ³)`: the physical profile, the physical
cutoff field and the image of the physical correction under `Hᵏ⁺³ ⊂ W^{k,4}`. -/
def physicalVelocitySobolev (k : ℕ) (t : ℝ) : Fin 3 → W^{k,4}(ℝ^3) :=
  physicalProfileWkFour D k t + physicalCutoffSobolev L k le_rfl t +
    vectorHilbertEmbeddingCLM (q := 4) k (by norm_num)
      (physicalCorrection L Uc (k + 2) (three_lt_two_mul_add_two k) t)

variable {L Uc}

/-- **The velocity is a smooth path in every `W^{k,4}`** on `(0, 1)`, for every correction. -/
theorem contDiffOn_physicalVelocitySobolev (hUc : L.IsCorrection Uc) (k : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (physicalVelocitySobolev L Uc k) (Ioo 0 1) := by
  let _ : NormedSpace ℝ (Fin 3 → W^{k,4}(ℝ^3)) := Pi.normedSpace
  refine contDiffOn_infty.mpr fun j ↦ ?_
  have hj : (j : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hp := (D.contDiffOn_physicalProfileWkFour k).of_le hj
  have hc := (L.contDiffOn_physicalCutoffSobolev_four k).of_le hj
  have hk := (vectorHilbertEmbeddingCLM (q := 4) k (by norm_num)).contDiff.comp_contDiffOn
    ((physical_time_regularity L Uc hUc).1 j (k + 2) (three_lt_two_mul_add_two k))
  exact (hp.add hc).add hk

/-- **The components of the velocity path are the velocity slice.** For every correction and
`0 < t ≤ 1` the base representatives of `physicalVelocitySobolev` are the components of the
slice of the physical velocity at `t`. -/
theorem baseRepresentative_physicalVelocitySobolev (hUc : L.IsCorrection Uc) (k : ℕ) {t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (j : Fin 3) :
    baseRepresentative (physicalVelocitySobolev L Uc k t j) =ᵐ[volume]
      fun x ↦ velocitySlice (physicalVelocity L Uc) t x j := by
  have hm := three_lt_two_mul_add_two k
  have hadd₁ := baseRepresentative_add_ae
    (physicalProfileWkFour D k t j + physicalCutoffSobolev L k le_rfl t j)
    (vectorHilbertEmbeddingCLM (q := 4) k (by norm_num)
      (physicalCorrection L Uc (k + 2) hm t) j)
  have hadd₂ := baseRepresentative_add_ae (physicalProfileWkFour D k t j)
    (physicalCutoffSobolev L k le_rfl t j)
  simp only [domainMeasure, Measure.restrict_univ] at hadd₁ hadd₂
  have hP := baseRepresentative_vectorWkpOfContDiff (k := k) (p := 4)
    (dilateField (physicalFactor (Real.log t)) D.U) (contDiff_dilateField _ D.contDiff_U)
    (fun m _ ↦ memLp_iteratedFDeriv_dilateField (physicalFactor_pos _).ne' D.contDiff_U
      (D.derivatives_memLp_four m)) j
  have hC := baseRepresentative_vectorWkpOfContDiff (k := k) (p := 4)
    (dilateField (physicalFactor (Real.log t)) (cutoffFieldFn L (Real.log t)))
    (contDiff_dilateField _ (contDiff_cutoffFieldFn L _))
    (fun m _ ↦ memLp_iteratedFDeriv_dilateField (physicalFactor_pos _).ne'
      (contDiff_cutoffFieldFn L _) (memLp_iteratedFDeriv_cutoffFieldFn L le_rfl _ m)) j
  have hK : baseRepresentative (vectorHilbertEmbeddingCLM (q := 4) k (by norm_num)
      (physicalCorrection L Uc (k + 2) hm t) j) =
        baseRepresentative (physicalCorrection L Uc (k + 2) hm t j) :=
    baseRepresentative_hilbertEmbeddingCLM k _ _
  have hcl := classicalRepresentativeCLM_ae (three_lt_two_mul_succ_sub_one hm)
    (physicalCorrection L Uc (k + 2) hm t j)
  rw [classicalRepresentativeCLM_physicalCorrection hUc hm ht ht1 j] at hcl
  filter_upwards [hadd₁, hadd₂, hP, hC, hcl] with x h₁ h₂ h₃ h₄ h₅
  change baseRepresentative (physicalProfileWkFour D k t j +
    physicalCutoffSobolev L k le_rfl t j + vectorHilbertEmbeddingCLM (q := 4) k (by norm_num)
      (physicalCorrection L Uc (k + 2) hm t) j) x = _
  rw [h₁, h₂, hK, ← h₅]
  change baseRepresentative (vectorWkpOfContDiff _ _ _ j) x +
    baseRepresentative (vectorWkpOfContDiff _ _ _ j) x + _ = _
  rw [h₃, h₄, velocitySlice, physicalVelocity_timeSpaceCons_eq L Uc ht x,
    L.dilateField_cutoffFieldFn ht x, dilateField, physicalFactor_log ht]
  simp only [PiLp.add_apply, PiLp.neg_apply, sub_eq_add_neg]

variable (L Uc) in
/-- The products `uᵢuⱼ` of the velocity components at time `t`, as rows in vector `Hᵏ`. -/
def physicalProductSobolev (k : ℕ) (t : ℝ) : Fin 3 → VectorH 3 k :=
  fun i ↦ WithLp.toLp 2 fun j ↦
    l4Product k (physicalVelocitySobolev L Uc k t i) (physicalVelocitySobolev L Uc k t j)

variable (L Uc) in
/-- The pressure at time `t` in `Hᵏ(ℝ³)`: the Riesz pressure operator applied to the products of
the velocity components. -/
def physicalPressureSobolev (k : ℕ) (t : ℝ) : W^{k,2}(ℝ^3) :=
  rieszPressureSobolev 3 k (physicalProductSobolev L Uc k t)

/-- **The pressure is a smooth path in every `Hᵏ`** on `(0, 1)`, for every correction. -/
theorem contDiffOn_physicalPressureSobolev (hUc : L.IsCorrection Uc) (k : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (physicalPressureSobolev L Uc k) (Ioo 0 1) := by
  let _ : NormedAddCommGroup (W^{k,4}(ℝ^3) →L[ℝ] W^{k,2}(ℝ^3)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (W^{k,4}(ℝ^3) →L[ℝ] W^{k,2}(ℝ^3)) := ContinuousLinearMap.toNormedSpace
  let _ : NormedSpace ℝ (Fin 3 → W^{k,4}(ℝ^3)) := Pi.normedSpace
  have hv := contDiffOn_physicalVelocitySobolev hUc k
  have hvi (i : Fin 3) : ContDiffOn ℝ (⊤ : ℕ∞) (fun t ↦ physicalVelocitySobolev L Uc k t i)
      (Ioo 0 1) := (contDiffOn_pi.mp hv) i
  have hprod : ContDiffOn ℝ (⊤ : ℕ∞) (physicalProductSobolev L Uc k) (Ioo 0 1) := by
    refine contDiffOn_pi.mpr fun i ↦ contDiffOn_piLp' 2 fun j ↦ ?_
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun t ↦ l4Product (n := 3) k
        (physicalVelocitySobolev L Uc k t i)) (Ioo 0 1) :=
      (l4Product (n := 3) k).contDiff.comp_contDiffOn (hvi i)
    exact h1.clm_apply (hvi j)
  exact (rieszPressureSobolev 3 k).contDiff.comp_contDiffOn hprod

/-- For every correction and `0 < t ≤ 1` the Riesz pressure of the velocity slice is almost
everywhere the base representative of the pressure path. -/
theorem rieszPressure_velocitySlice_ae_eq (hUc : L.IsCorrection Uc) (k : ℕ) {t : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) :
    rieszPressure (velocitySlice (physicalVelocity L Uc) t) =ᵐ[volume]
      baseRepresentative (physicalPressureSobolev L Uc k t) := by
  refine rieszPressure_ae_eq_rieszPressureSobolev (by norm_num) _ fun i j ↦ ?_
  filter_upwards [l4Product_base_ae (physicalVelocitySobolev L Uc k t i)
      (physicalVelocitySobolev L Uc k t j),
    baseRepresentative_physicalVelocitySobolev hUc k ht ht1 i,
    baseRepresentative_physicalVelocitySobolev hUc k ht ht1 j] with x h₁ h₂ h₃
  change baseRepresentative (l4Product k (physicalVelocitySobolev L Uc k t i)
    (physicalVelocitySobolev L Uc k t j)) x = _
  rw [h₁, h₂, h₃]

/-- **The pressure slice is the classical representative of the pressure path.** For every
correction, `0 < t ≤ 1` and `k ≥ 3` the Riesz pressure of the velocity slice is the classical
representative of the pressure path in `Hᵏ`. -/
theorem rieszPressure_velocitySlice_eq (hUc : L.IsCorrection Uc)
    {k : ℕ} (hk : ((3 : ℕ) : ℝ) < 2 * ((k : ℝ) - 1)) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    rieszPressure (velocitySlice (physicalVelocity L Uc) t) =
      classicalRepresentativeCLM hk (physicalPressureSobolev L Uc k t) := by
  refine continuousRepresentative_eq (classicalRepresentativeCLM hk _).continuous ?_
  exact (classicalRepresentativeCLM_ae hk _).trans
    ((rieszPressure_velocitySlice_ae_eq hUc k ht ht1).symm.trans (rieszPressure_ae_eq _))

/-- **Every pressure slice is smooth.** For every correction and `0 < t ≤ 1` the Riesz pressure
of the velocity slice is smooth. -/
theorem contDiff_rieszPressure_velocitySlice (hUc : L.IsCorrection Uc) {t : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) :
    ContDiff ℝ (⊤ : ℕ∞) (rieszPressure (velocitySlice (physicalVelocity L Uc) t)) := by
  refine contDiff_infty.mpr fun r ↦ ?_
  rw [rieszPressure_velocitySlice_eq hUc (three_lt_two_mul_sub_one_add_three r) ht ht1]
  exact contDiff_classicalRepresentativeCLM _ (by push_cast; linarith) _

/-- **Joint smoothness of the pressure.** For every correction, the physical pressure is jointly
smooth in `(t, x)` on `(0, 1) × ℝ³`. -/
theorem contDiffOn_physicalPressure (hUc : L.IsCorrection Uc) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ^3 ↦ physicalPressure L Uc (timeSpaceCons p.1 p.2))
      (Ioo 0 1 ×ˢ univ) := by
  refine contDiffOn_infty.mpr fun r ↦ ?_
  have hk := three_lt_two_mul_sub_one_add_three r
  have hr : ((3 : ℕ) : ℝ) < 2 * (((r + 3 : ℕ) : ℝ) - (r : ℝ) - 1) := by
    push_cast
    linarith
  have hu : ContDiffOn ℝ r (physicalPressureSobolev L Uc (r + 3)) (Ioo 0 1) :=
    (contDiffOn_physicalPressureSobolev hUc (r + 3)).of_le (by exact_mod_cast le_top)
  refine (PDE.Hyperbolic.NonlinearWave.Cauchy.contDiffOn_joint_classicalRepresentative
    isOpen_Ioo hk hr hu).congr fun p hp ↦ ?_
  rw [physicalPressure_timeSpaceCons L Uc hp.1.1,
    rieszPressure_velocitySlice_eq hUc hk hp.1.1 hp.1.2.le]

/-- **The physical pressure is smooth on the open slab** `(0, 1) × ℝ³`, for every correction. -/
theorem contDiffAt_physicalPressure (hUc : L.IsCorrection Uc)
    {z : ℝ^(3 + 1)} (hz : z ∈ IncompressibleFlow.finiteTimeDomain 3 1) :
    ContDiffAt ℝ (⊤ : ℕ∞) (physicalPressure L Uc) z :=
  contDiffAt_of_contDiffOn_timeSpaceCons (isOpen_Ioo.prod isOpen_univ)
    (contDiffOn_physicalPressure hUc) ⟨⟨hz.1, hz.2⟩, mem_univ _⟩

end NavierStokes.Nonuniqueness.UnstableProfile.Localization
