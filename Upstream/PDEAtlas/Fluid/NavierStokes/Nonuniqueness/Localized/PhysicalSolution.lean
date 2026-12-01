/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.NavierStokes.Nonuniqueness.PhysicalSolution
public import Upstream.PDEAtlas.Fluid.NavierStokes.Nonuniqueness.Localized.PhysicalEnergyClass

/-!
# The classical solution of a localization and a correction

## Motivation

Hou, Wang and Yang (arXiv:2509.25116v3, p. 20) conclude that `u` takes the datum `u_loc`
strongly in `L²`, lies in the energy class and is smooth at positive times. PDEAtlas proves for
its family that `u` and its pressure are a classical solution on `(0, 1) × ℝ³` in the classical
energy class, with `L²` trace `u_loc`. Does this hold for every localization and every correction?

## The idea

Yes, and the trace needs only a path that is bounded on `τ ≤ 0`. In similarity variables
`u(t) = e^{σ/2} W(log t)(e^{σ/2} ·)` with `σ = -log t`, and this dilation multiplies `L²` norms
by `t^{1/4}`. Write `W(τ) = (Ũ - G₁ * u_in) + G₁ * (u_loc)_τ + U_cor(τ)`. The first and the last
term are bounded in `L²` on `τ ≤ 0`, so after the dilation they tend to `0` as `t → 0`. The
middle term becomes the heat flow `e^{tΔ} u_loc`, which tends to `u_loc` in `L²`. The slices
are bounded in `L²` on `(0, 1]`, and for a continuous path they are continuous into `L²` at
positive times. The pressure slices satisfy `‖p(t)‖_{L²} ≤ 9 ‖u(t)‖²_{L⁴}`, and
`‖u(t)‖_{L⁴} ≤ A t^{-1/8} + B t^{-3/8}`, so `‖p(t)‖_{L²}` is integrable on `(0, 1]`. With the
gradient bound of `PhysicalEnergyClass` these are the fields of `ClassicalEnergyClass`.

## Main results

All for **all** localizations `L` of the far field of an unstable profile.

* `physical_trace` (**all** paths bounded on `τ ≤ 0`): `u(t) → u_loc` in `L²` as `t → 0⁺`.
* `tendsto_eLpNorm_velocitySlice_sub` (**all** continuous paths, all `t₀ > 0`): `u(t) → u(t₀)`
  in `L²` as `t → t₀`.
* `integrableOn_eLpNorm_physicalPressure` (**all** corrections): `t ↦ ‖p(t)‖_{L²}` is
  integrable on `(0, 1]`.
* `physical_classicalEnergyClass` (**all** corrections): the physical velocity and pressure
  satisfy `ClassicalEnergyClass` with horizon `1`.
* `physical_classical` (**all** corrections, all points of `(0, 1) × ℝ³`): `u` and `p` are
  smooth, `u` is divergence free, and the momentum equation of `unforcedProblem L.datum hu₀`
  holds, for any proof `hu₀` that the datum is divergence free in distributions.
* `physical_injective_at_one` (**all** pairs of paths): if the two velocities are equal at time
  one, the paths have the same value at `τ = 0`.

## Relations

These are the general form of PDEAtlas's `physical_trace`, `physical_classicalEnergyClass`,
`physical_classical` and `physical_injective_at_one`. The proofs are those of PDEAtlas, with
its remainder and datum replaced by those of `L` and its path replaced by `U_cor`. PDEAtlas's
objects are the case `UnstableProfile.explicitLocalization` and the path
`ancientLift η (ancientCorrection D R s)`, and its `physical_injective_at_one` concludes
`s = s'`. Uses PDEAtlas's `tendsto_eLpNorm_dilate_sub` and, for `physical_classical`, the
modules of this folder before it. `AncientFamily` proves that this path is a correction.

## What stays open

This folder builds no `SuitableLerayHopfSolution`, and it constructs no correction:
`AncientFamily` shows that PDEAtlas's paths are corrections. The solution object, and Theorem 1
for every localization and every sequence of corrections with pairwise different values at
`τ = 0` (`lerayHopfFamily_of_isCorrection`), are in
`NavierStokes.Nonuniqueness.Exact.Leray.Solution`. The corrections of the fixed points of (2.30) are
in
`NavierStokes.Nonuniqueness.Exact.Leray.Family` (`IsLocalization.isCorrection_of_fixedPoint`).
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology SobolevSpace SobolevSpace.GraphSpace
open HeatEquation.WholeSpace IncompressibleFlow PDE.Common PDE.Analysis.Evolution
open scoped NNReal ENNReal Sobolev

namespace NavierStokes.Nonuniqueness.UnstableProfile.Localization

set_option linter.missingDocs true

variable {D : UnstableProfile} {L : D.Localization} {Uc : ℝ → VectorH 3 3}

/-! ### Continuity of the velocity slices in `L²` -/

/-- **The velocity slices are continuous into `L²`** at every positive time, for a continuous
path. -/
theorem tendsto_eLpNorm_velocitySlice_sub (hUcont : Continuous Uc) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    Tendsto (fun t ↦ eLpNorm (velocitySlice (physicalVelocity L Uc) t -
      velocitySlice (physicalVelocity L Uc) t₀) 2 volume) (𝓝 t₀) (𝓝 0) := by
  set W := similarityVelocity L Uc
  set dil : ℝ → (ℝ^3 → ℝ^3) → ℝ^3 → ℝ^3 := fun σ f x ↦
    Real.exp (σ / 2) • f (Real.exp (σ / 2) • x)
  have hW (τ : ℝ) := memLp_similarityVelocity L Uc (le_refl (2 : ℝ≥0∞)) τ
  have hslice {t : ℝ} (ht : 0 < t) :
      velocitySlice (physicalVelocity L Uc) t = dil (-Real.log t) (W (Real.log t)) := by
    rw [velocitySlice_physicalVelocity_eq L Uc ht]
  have hsplit {t : ℝ} (ht : 0 < t) :
      velocitySlice (physicalVelocity L Uc) t - velocitySlice (physicalVelocity L Uc) t₀ =
        dil (-Real.log t) (W (Real.log t) - W (Real.log t₀)) +
          (dil (-Real.log t) (W (Real.log t₀)) - dil (-Real.log t₀) (W (Real.log t₀))) := by
    rw [hslice ht, hslice ht₀]
    funext x
    simp only [dil, Pi.sub_apply, Pi.add_apply, smul_sub]
    abel
  -- the first term
  have hlog : Tendsto Real.log (𝓝 t₀) (𝓝 (Real.log t₀)) :=
    (Real.continuousAt_log ht₀.ne').tendsto
  have hfac : Tendsto (fun t ↦ ENNReal.ofReal (Real.exp (-Real.log t / 2 *
      (1 - Module.finrank ℝ (ℝ^3) * (2 : ℝ≥0∞)⁻¹.toReal)))) (𝓝 t₀)
      (𝓝 (ENNReal.ofReal (Real.exp (-Real.log t₀ / 2 *
        (1 - Module.finrank ℝ (ℝ^3) * (2 : ℝ≥0∞)⁻¹.toReal))))) := by
    refine ENNReal.tendsto_ofReal ((Real.continuous_exp.tendsto _).comp ?_)
    exact ((hlog.neg.div_const 2).mul_const _)
  have hW₀ := (tendsto_eLpNorm_similarityVelocity_sub L Uc hUcont (le_refl (2 : ℝ≥0∞))
    (Real.log t₀)).comp hlog
  have h₁ : Tendsto (fun t ↦ eLpNorm (dil (-Real.log t) (W (Real.log t) - W (Real.log t₀))) 2
      volume) (𝓝 t₀) (𝓝 0) := by
    have h := ENNReal.Tendsto.mul hfac (Or.inr ENNReal.zero_ne_top) hW₀
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h
    refine h.congr fun t ↦ ?_
    exact (eLpNorm_dilate ((hW _).aestronglyMeasurable.sub (hW _).aestronglyMeasurable)
      (-Real.log t)).symm
  -- the second term
  have h₂ : Tendsto (fun t ↦ eLpNorm (dil (-Real.log t) (W (Real.log t₀)) -
      dil (-Real.log t₀) (W (Real.log t₀))) 2 volume) (𝓝 t₀) (𝓝 0) :=
    (tendsto_eLpNorm_dilate_sub (hW (Real.log t₀)) one_le_two ENNReal.ofNat_ne_top
      (-Real.log t₀)).comp hlog.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using h₁.add h₂) (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [Ioi_mem_nhds ht₀] with t ht
  rw [hsplit ht]
  exact eLpNorm_add_le one_le_two

/-! ### The initial trace -/

/-- Undoing the parabolic scaling of the time-one heat flow of the rescaled localized datum gives
the heat flow of the datum: `e^{-τ/2} (G₁ * (u_loc)_τ)(e^{-τ/2} x) = (e^{e^τ Δ} u_loc)(x)`. -/
theorem dilate_gaussianFlow_localizedDatum (L : D.Localization) {t : ℝ} (ht : 0 < t)
    (x : ℝ^3) :
    Real.exp (-Real.log t / 2) • (gaussianFlow 1 fun y ↦ Real.exp (Real.log t / 2) •
        L.datum (Real.exp (Real.log t / 2) • y))
          (Real.exp (-Real.log t / 2) • x) =
      gaussianFlow t L.datum x := by
  set u := L.datum
  set b := Real.exp (Real.log t / 2)
  have hb : 0 < b := Real.exp_pos _
  have hscale := gaussianFlow_scaling hb 1 u (Real.exp (-Real.log t / 2) • x)
  have hb2 : b ^ 2 * 1 = t := by
    rw [mul_one, sq, ← Real.exp_add, add_halves, Real.exp_log ht]
  have hbb : b • Real.exp (-Real.log t / 2) • x = x := by
    rw [smul_smul, ← Real.exp_add]
    ring_nf
    simp
  rw [hb2, hbb] at hscale
  rw [gaussianFlow_const_smul 1 b (fun y ↦ u (b • y)), Pi.smul_apply, ← hscale, smul_smul,
    ← Real.exp_add]
  ring_nf
  simp

/-- **The `L²` initial trace of the physical solutions.** For every path that is bounded on
`τ ≤ 0` the velocity slices tend to the datum of the localization in `L²` as `t → 0⁺`.

Why it matters: this is "`u(t) → u_loc` strongly in `L²`" of Hou, Wang and Yang (p. 20), which
lets the energy equality start at the datum.
Proof idea: `u(t) = e^{tΔ} u_loc + t^{-1/2} V(·/√t) + u_cor(t)` with `V = Ũ - G₁ * u_in`. The
heat flow tends to `u_loc`, and the other two parts have `L²` norms of order `t^{1/4}`. -/
theorem physical_trace (hUb : ∃ M, ∀ τ ≤ 0, ‖Uc τ‖ ≤ M) :
    Tendsto (fun t ↦ eLpNorm (velocitySlice (physicalVelocity L Uc) t -
      L.datum) 2 volume) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨Mb, hMb⟩ := hUb
  set u := L.datum
  set V := D.U - gaussianFlow 1 fun x ↦ ‖x‖⁻¹ • D.A x
  set H : ℝ → ℝ^3 → ℝ^3 := fun τ ↦ gaussianFlow 1 fun x ↦ Real.exp (τ / 2) •
    u (Real.exp (τ / 2) • x)
  set dil : ℝ → (ℝ^3 → ℝ^3) → ℝ^3 → ℝ^3 := fun σ f x ↦
    Real.exp (σ / 2) • f (Real.exp (σ / 2) • x)
  obtain ⟨hV2, -⟩ := D.memLp_sub_gaussianFlow_farField
  obtain ⟨K, hK0, hK⟩ := exists_eLpNorm_correctionField_le
  have hu2 : MemLp u 2 volume := L.memLp_datum (by norm_num)
  -- the decomposition
  have hsplit {t : ℝ} (ht : 0 < t) :
      velocitySlice (physicalVelocity L Uc) t - u =
        dil (-Real.log t) V + (gaussianFlow t u - u) +
          dil (-Real.log t) (correctionField Uc (Real.log t)) := by
    rw [velocitySlice_physicalVelocity_eq L Uc ht]
    funext x
    have hW : similarityVelocity L Uc (Real.log t) =
        V + H (Real.log t) + correctionField Uc (Real.log t) := by
      rw [similarityVelocity, profile_add_cutoffField]
    have hH := dilate_gaussianFlow_localizedDatum L ht x
    simp only [dil, Pi.sub_apply, Pi.add_apply, hW, smul_add] at hH ⊢
    rw [hH]
    abel
  -- the factor `t^{1/4}`
  have hfac : Tendsto (fun t ↦ ENNReal.ofReal (Real.exp (-Real.log t / 2 *
      (1 - Module.finrank ℝ (ℝ^3) * (2 : ℝ≥0∞)⁻¹.toReal)))) (𝓝[>] 0) (𝓝 0) := by
    have hlim : Tendsto (fun t ↦ -Real.log t / 2 *
        (1 - Module.finrank ℝ (ℝ^3) * (2 : ℝ≥0∞)⁻¹.toReal)) (𝓝[>] 0) atBot := by
      have hc : (1 - (Module.finrank ℝ (ℝ^3) : ℝ) * (2 : ℝ≥0∞)⁻¹.toReal) = -(1 / 2) := by
        simp [finrank_euclideanSpace]
        norm_num
      rw [hc]
      have h := Real.tendsto_log_nhdsGT_zero.atBot_mul_const (r := 1 / 4) (by norm_num)
      refine h.congr fun t ↦ ?_
      ring
    simpa using ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp hlim)
  have h₁ : Tendsto (fun t ↦ eLpNorm (dil (-Real.log t) V) 2 volume) (𝓝[>] 0) (𝓝 0) := by
    have h := ENNReal.Tendsto.mul_const hfac (Or.inr hV2.eLpNorm_ne_top)
    rw [zero_mul] at h
    exact h.congr fun t ↦ (eLpNorm_dilate hV2.aestronglyMeasurable (-Real.log t)).symm
  have h₂ := tendsto_eLpNorm_gaussianFlow_sub_self hu2
  have h₃ : Tendsto (fun t ↦ eLpNorm (dil (-Real.log t)
      (correctionField Uc (Real.log t))) 2 volume) (𝓝[>] 0) (𝓝 0) := by
    have hb := ENNReal.Tendsto.mul_const hfac (b := ENNReal.ofReal (K * max Mb 0))
      (Or.inr ENNReal.ofReal_ne_top)
    rw [zero_mul] at hb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with t ht
    have hτ : Real.log t ≤ 0 := Real.log_nonpos ht.1.le ht.2.le
    rw [eLpNorm_dilate (hK Uc le_rfl (Real.log t) 0).1.aestronglyMeasurable]
    refine mul_le_mul_right ((hK Uc le_rfl (Real.log t) 0).2.1.trans
      (ENNReal.ofReal_le_ofReal ?_)) _
    exact mul_le_mul_of_nonneg_left ((hMb _ hτ).trans (le_max_left _ _)) hK0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (h₁.add h₂).add h₃) (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [hsplit ht]
  exact (eLpNorm_add_le one_le_two).trans (add_le_add (eLpNorm_add_le one_le_two) le_rfl)

/-! ### The pressure -/

/-- Every slice of the physical pressure is square integrable. -/
theorem memLp_physicalPressure_slice (L : D.Localization) (Uc : ℝ → VectorH 3 3) (t : ℝ) :
    MemLp (fun x ↦ physicalPressure L Uc (timeSpaceCons t x)) 2 volume := by
  rcases le_or_gt t 0 with ht | ht
  · simp only [physicalPressure_timeSpaceCons_of_nonpos L Uc ht]
    exact MemLp.zero
  · simp only [physicalPressure_timeSpaceCons L Uc ht]
    exact memLp_two_rieszPressure _

/-- The pressure slices are bounded by the velocity in `L⁴`: `‖p(t)‖_{L²} ≤ 9 ‖u(t)‖²_{L⁴}`. -/
theorem toReal_eLpNorm_physicalPressure_slice_le {t : ℝ} (ht : 0 < t) :
    (eLpNorm (fun x ↦ physicalPressure L Uc (timeSpaceCons t x)) 2 volume).toReal ≤
      9 * (eLpNorm (velocitySlice (physicalVelocity L Uc) t) 4 volume).toReal ^ 2 := by
  simp only [physicalPressure_timeSpaceCons L Uc ht]
  have h := toReal_eLpNorm_rieszPressure_le
    (memLp_velocitySlice_physicalVelocity L Uc (q := 4) (by norm_num) ht)
  norm_num at h
  exact h

/-- **The pressure lies in `L¹(0, 1; L²)`**, for every correction. -/
theorem integrableOn_eLpNorm_physicalPressure (hUc : L.IsCorrection Uc) :
    IntegrableOn (fun t ↦ (eLpNorm (fun x ↦ physicalPressure L Uc (timeSpaceCons t x)) 2
      volume).toReal) (Ioc 0 1) := by
  obtain ⟨A, B, hA, hB, hAB⟩ := exists_toReal_eLpNorm_velocitySlice_le L Uc hUc.bounded (p := 2)
      (q := 4)
    one_le_two (by norm_num) (by norm_num) (by norm_num)
  -- measurability from the continuity of the pressure path
  have hmeas : AEStronglyMeasurable (fun t ↦ (eLpNorm (fun x ↦
      physicalPressure L Uc (timeSpaceCons t x)) 2 volume).toReal)
      (volume.restrict (Ioc 0 1)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hc : ContinuousOn (fun t ↦ ‖wkpBaseCoordinateCLM (physicalPressureSobolev L Uc 3 t)‖)
        (Ioo 0 1) :=
      continuous_norm.comp_continuousOn ((wkpBaseCoordinateCLM :
        W^{3,2}(ℝ^3) →L[ℝ] DerivLp 3 2 univ).continuous.comp_continuousOn
          (contDiffOn_physicalPressureSobolev hUc 3).continuousOn)
    refine (hc.aestronglyMeasurable measurableSet_Ioo).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simp only [physicalPressure_timeSpaceCons L Uc ht.1]
    rw [eLpNorm_congr_ae (rieszPressure_velocitySlice_ae_eq hUc 3 ht.1 ht.2.le), Lp.norm_def]
    simp only [domainMeasure, Measure.restrict_univ]
    rfl
  have hint : IntegrableOn (fun t : ℝ ↦ 18 * A ^ 2 * t ^ (-(1 / 4) : ℝ) +
      18 * B ^ 2 * t ^ (-(3 / 4) : ℝ)) (Ioc 0 1) := by
    refine Integrable.add (Integrable.const_mul ?_ _) (Integrable.const_mul ?_ _)
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  refine Integrable.mono' hint hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  have h₁ := toReal_eLpNorm_physicalPressure_slice_le (L := L) (Uc := Uc) ht.1
  have h₂ := hAB t ht
  rw [show ENNReal.ofReal 4 = 4 by norm_num] at h₂
  have h₀ : 0 ≤ (eLpNorm (velocitySlice (physicalVelocity L Uc) t) 4 volume).toReal :=
    ENNReal.toReal_nonneg
  have e₁ : t ^ ((3 / (4 : ℝ) - 1) / 2) = t ^ (-(1 / 8) : ℝ) := by norm_num
  have e₂ : t ^ ((3 / (4 : ℝ) - 3 / 2) / 2) = t ^ (-(3 / 8) : ℝ) := by norm_num
  rw [e₁, e₂] at h₂
  have q₁ : (t ^ (-(1 / 8) : ℝ)) ^ 2 = t ^ (-(1 / 4) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.1.le]
    norm_num
  have q₂ : (t ^ (-(3 / 8) : ℝ)) ^ 2 = t ^ (-(3 / 4) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.1.le]
    norm_num
  have hsq := pow_le_pow_left₀ h₀ h₂ 2
  have hx₁ : 0 ≤ t ^ (-(1 / 8) : ℝ) := Real.rpow_nonneg ht.1.le _
  have hx₂ : 0 ≤ t ^ (-(3 / 8) : ℝ) := Real.rpow_nonneg ht.1.le _
  rw [← q₁, ← q₂]
  nlinarith [sq_nonneg (A * t ^ (-(1 / 8) : ℝ) - B * t ^ (-(3 / 8) : ℝ))]

/-! ### The physical solutions -/

/-- For a path that is bounded in vector `H³` on `τ ≤ 0`, the slices of the physical velocity
are bounded in `L²` on `(0, 1]`. -/
theorem exists_eLpNorm_velocitySlice_le (hUb : ∃ M, ∀ τ ≤ 0, ‖Uc τ‖ ≤ M) :
    ∃ C : ℝ, ∀ t ∈ Ioc (0 : ℝ) 1,
      eLpNorm (velocitySlice (physicalVelocity L Uc) t) 2 volume ≤ ENNReal.ofReal C := by
  obtain ⟨A, B, hA, hB, hAB⟩ := exists_toReal_eLpNorm_velocitySlice_le L Uc hUb (p := 2) (q := 2)
    one_le_two (by norm_num) le_rfl le_rfl
  refine ⟨A + B, fun t ht ↦ ?_⟩
  have h := hAB t ht
  rw [show ENNReal.ofReal 2 = 2 by norm_num] at h
  have hfin := (memLp_velocitySlice_physicalVelocity L Uc (q := 2) le_rfl ht.1).eLpNorm_ne_top
  rw [← ENNReal.ofReal_toReal hfin]
  refine ENNReal.ofReal_le_ofReal (h.trans ?_)
  have e : t ^ ((3 / (2 : ℝ) - 3 / 2) / 2) = 1 := by norm_num
  have h₁ : t ^ ((3 / (2 : ℝ) - 1) / 2) ≤ 1 :=
    Real.rpow_le_one ht.1.le ht.2 (by norm_num)
  rw [e]
  nlinarith

/-- **The energy class of the physical solutions.** For every correction, the physical velocity and
pressure lie in the classical energy class on `(0, 1]`.

Why it matters: this is "`u ∈ L^∞_t L²_x ∩ L²_t H¹_x`" of Hou, Wang and Yang (p. 20), with the
integrability of the pressure and the continuity of the slices in `L²`. It is the hypothesis of
the energy theory of classical solutions.
Proof idea: the slices are bounded in `L²` (`exists_eLpNorm_velocitySlice_le`), the squared
gradient norm is integrable (`integrableOn_sq_eLpNorm_fderiv_velocitySlice_physicalVelocity`),
the pressure is bounded by the `L⁴` norms of the slices, and the slices are continuous in
`L²`. -/
theorem physical_classicalEnergyClass (hUc : L.IsCorrection Uc) :
    ClassicalEnergyClass (physicalVelocity L Uc) (physicalPressure L Uc) 1 := by
  exact
    { time_pos := one_pos
      slice_contDiff := fun t ht ↦
        (contDiff_velocitySlice_physicalVelocity hUc ht.1 ht.2).of_le (by simp)
      velocity_memLp := fun t ht ↦ memLp_velocitySlice_physicalVelocity L Uc le_rfl ht.1
      gradient_memLp := fun t ht ↦ memLp_fderiv_velocitySlice_physicalVelocity hUc ht.1 ht.2
      pressure_memLp := fun t _ ↦ memLp_physicalPressure_slice L Uc t
      velocity_bounded := exists_eLpNorm_velocitySlice_le hUc.bounded
      gradient_sq_integrableOn :=
        integrableOn_sq_eLpNorm_fderiv_velocitySlice_physicalVelocity hUc
      pressure_integrableOn := integrableOn_eLpNorm_physicalPressure hUc
      tendsto_velocity := fun t ht ↦
        (tendsto_eLpNorm_velocitySlice_sub hUc.continuous ht.1).mono_left nhdsWithin_le_nhds }

/-- **The physical solutions are classical.** For every correction, at every point of `(0, 1) × ℝ³`
the physical velocity and pressure are smooth, the velocity is divergence free, and they satisfy the
momentum equation of the unforced Navier–Stokes problem with the datum of the localization. Here
`hu₀` is any proof that the datum is divergence free in distributions; `L.divergenceFree_datum`
is one.

Why it matters: a classical solution in the energy class with an `L²` trace is a suitable
Leray–Hopf solution, so this is the step from the correction to Theorem 1.
Proof idea: the four clauses are `physical_time_regularity`, `contDiffAt_physicalPressure`,
`divergenceFreeAt_physical` and `momentumEquationAt_physical`. -/
theorem physical_classical (hUc : L.IsCorrection Uc)
    (hu₀ : DistributionallyDivergenceFree L.datum) :
    ∀ z ∈ IncompressibleFlow.finiteTimeDomain 3 1,
      ContDiffAt ℝ (⊤ : ℕ∞) (physicalVelocity L Uc) z ∧
        ContDiffAt ℝ (⊤ : ℕ∞) (physicalPressure L Uc) z ∧
        DivergenceFreeAt (physicalVelocity L Uc) z ∧
        MomentumEquationAt (unforcedProblem L.datum hu₀)
          (physicalVelocity L Uc) (physicalPressure L Uc) z :=
  fun _ hz ↦ ⟨(physical_time_regularity L Uc hUc).2 _ hz, contDiffAt_physicalPressure hUc hz,
    divergenceFreeAt_physical hUc hz, momentumEquationAt_physical hUc hu₀ hz⟩

/-- **Paths with different values at `τ = 0` give different velocities at time one.** If the
velocities of two paths agree at time one, the paths have the same value at `τ = 0`. -/
theorem physical_injective_at_one {Uc' : ℝ → VectorH 3 3}
    (h : velocitySlice (physicalVelocity L Uc) 1 = velocitySlice (physicalVelocity L Uc') 1) :
    Uc 0 = Uc' 0 :=
  eq_of_velocitySlice_physicalVelocity_one_ae_eq (Filter.EventuallyEq.of_eq h)

end NavierStokes.Nonuniqueness.UnstableProfile.Localization
