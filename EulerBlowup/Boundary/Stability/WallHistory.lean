/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.ProfileStream
public import EulerBlowup.Boundary.Stability.SplitHistory
public import EulerBlowup.Boundary.Normalization.Existence
public import EulerBlowup.Boundary.Normalization.ParticleField
import BoussinesqBlowup.Boundary.WellPosedness.Existence
import PDE.Analysis.Calculus.SmoothFamilyEvolution
import PDE.FDeriv.PartialDeriv.Within
import BoussinesqBlowup.Boundary.Analysis.EnergyContinuity

/-!
# The history of the normalized rescaling

## Motivation

The estimates of the bootstrap are stated for admissible split histories. The local theory
gives a solution of the physical system near the wall. Is the normalized rescaling of this
solution an admissible history, so that the estimates apply to a solution that exists? (step 4
of the Euler outline, with the solution of step 1; the setting of Part I, Section 6.4;
question `bb-steps`)

## The idea

For the normalized rescaling of a solution `Q` of the physical system near the wall
(`IsWallNormalizationSetting`), `wallHistory` is the split history of Part I, Section 6.4 with
the rescaled solution, its scale and rates, and the profile streams `Ψ̄(t)` of the truncated
profile at the scales `C_l(t)` (`profileStreams`); the split itself is attached later for each
horizon. Its admissibility (`SplitHistory.IsAdmissible`) collects the facts of the local
theory after the normalization: the rescaled class, the data, `c_l = c̄_l` (by the initial jet
matching), `E_in,m < E_*` (the energy of the initial perturbation sees only the closed upper
half-plane, `modifiedEnergy₄_congr`), the profile streams at the scales `8 C_l ν ≤ 1`, the
regularity, symmetry and joint continuity of the rescaled slices (dilations of the physical
ones), and the particle field of the rescaled system
(`IsWallNormalizationSetting.isRescaledParticleField`: the rescaled particle field of the
physical one with a smooth cutoff).

## Main results

* `wallHistory` (definition): the history of the normalized rescaling of `Q` at the initial
  scale `C₀`, with the profile streams of the truncation `(χ, ν)`, the remainder zero and the
  horizon zero (no split yet).
* `profileStreams` (definition): the rescaled streams `Ψ̄(t)` of the truncated profile at the
  scales `C_l(t)`, where they exist (zero otherwise), with
  `isRescaledStream_profileStreams`.
* `IsWallNormalizationSetting.isAdmissible_wallHistory`: the history is admissible on the life
  span `[0, T)` of the rescaled times. The hypotheses are `P.Spec`, a truncation cutoff,
  admissible data of order `k ≥ 5`, the initial data of the rescaled solution, `c_l = c̄_l` on
  the life span, `E_in,m < E_*`, `8 C₀ ν ≤ 1`, the scale at most `C₀`, and the Hölder classes,
  the continuous spatial jets and the symmetry of the slices of `Q` (all settings with
  `IsWallNormalizationSetting`, all `C₀ > 0`).
* `IsWallNormalizationSetting.isRescaledParticleField`: the rescaled particle field is a
  particle field of the rescaled system (`IsRescaledParticleField`), for a `C²` cutoff between
  the balls of radii `1/8` and `1/4` (all settings).
* `IsWallNormalizationSetting.vorticity_slice_eq`,
  `IsWallNormalizationSetting.temperature_slice_eq`,
  `IsWallNormalizationSetting.isSmoothFamilyOn_rescaled`: the rescaled slices are dilations of
  the physical ones at the clock time and are smooth families of the same orders.
* `modifiedEnergy₄_congr`, `scalarFunctional_congr`, `ofScalars_component_eqOn`: `E_{4,m}` and
  the scalar functionals see the states on the closed upper half-plane only.
* `IsTangentiallyOdd.const_mul_comp_smul`, `IsTangentiallyEven.const_mul_comp_smul`: dilations
  and amplitudes keep the symmetry in `x`.

## Relations

The normalized rescaling `wallRescaling`, `wallRescaledSolution` and the setting
`IsWallNormalizationSetting` are in `Normalization/Rescaling.lean`, the rescaled particle
field in `Normalization/ParticleField.lean`. `SplitHistory.IsAdmissible` is defined in
`SplitHistory.lean`, `IsRescaledParticleField` in `RescaledParticleField.lean`, and the
streams of the truncated profile exist by `ProfileStream.lean`.

`Closing.lean` uses `wallHistory` and
`IsWallNormalizationSetting.isAdmissible_wallHistory` for the solution of the local theory,
and supplies the hypotheses listed above. `ScaleContinuity.lean` uses
`IsTangentiallyOdd.const_mul_comp_smul`.

## What stays open

Nothing in this module. The facts of the local theory after the normalization are hypotheses
of `IsWallNormalizationSetting.isAdmissible_wallHistory`; they are proved where the theorem is
used, in `Closing.lean`.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Section 6.4.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup PDE PDE.Common PDE.Analysis
open HalfPlane (lifeSpan)
open scoped ENNReal NNReal Topology

set_option linter.missingDocs true

/-! ### The energy sees the closed upper half-plane only -/

/-- The scalar functionals see the states on the closed upper half-plane only. -/
theorem scalarFunctional_congr {W₁ W₁' W W' : PerturbationState}
    (h₁ : ∀ j, EqOn (W₁.component j) (W₁'.component j) {x | 0 ≤ x 1})
    (h : ∀ j, EqOn (W.component j) (W'.component j) {x | 0 ≤ x 1}) (k : Fin 6) :
    scalarFunctional W₁ W k = scalarFunctional W₁' W' k := by
  have hq : quadrant ⊆ {x : ℝ^2 | 0 ≤ x 1} := fun x hx ↦ le_of_lt hx.2
  have hu : upperHalfPlane ⊆ {x : ℝ^2 | 0 ≤ x 1} := fun x hx ↦ le_of_lt (show 0 < x 1 from hx)
  have hstrain {f g : ℝ^2 → ℝ} (hfg : EqOn f g {x | 0 ≤ x 1}) :
      strainAtOrigin f = strainAtOrigin g := by
    unfold strainAtOrigin
    congr 1
    refine MeasureTheory.setIntegral_congr_fun isOpen_quadrant.measurableSet fun y hy ↦ ?_
    simp only [hfg (hq hy)]
  fin_cases k
  · exact hstrain fun x hx ↦ congrArg (· * odeCutoff x) ((h₁ 0) hx)
  · exact hstrain fun x hx ↦ congrArg (· * odeCutoff x) ((h₁ 1) hx)
  · exact hstrain (h 0)
  · exact hstrain (h₁ 1)
  · exact mixedDerivAtOrigin_congr ((h 1).mono hu)
  · exact mixedDerivAtOrigin_congr ((h 0).mono hu)

/-- **`E_{4,m}` sees the states on the closed upper half-plane only.** -/
theorem modifiedEnergy₄_congr {ν : ℝ} {W₁ W₁' W W' : PerturbationState}
    (h₁ : ∀ j, EqOn (W₁.component j) (W₁'.component j) {x | 0 ≤ x 1})
    (h : ∀ j, EqOn (W.component j) (W'.component j) {x | 0 ≤ x 1}) :
    modifiedEnergy₄ ν W₁ W = modifiedEnergy₄ ν W₁' W' := by
  have hq : quadrant ⊆ {x : ℝ^2 | 0 ≤ x 1} := fun x hx ↦ le_of_lt hx.2
  rw [modifiedEnergy₄_eq_max, modifiedEnergy₄_eq_max]
  congr 1
  · unfold innerEnergy
    refine iSup_congr fun c ↦ iSup_congr fun p ↦ iSup_congr fun hp ↦ ?_
    have hpd := innerDomain_subset ν c hp
    congr 2
    cases c with
    | decay i => simp only [EnergyComponent.value, (h₁ i) (hq hpd)]
    | axis => simp only [EnergyComponent.value, show W₁.omega p = W₁'.omega p from (h₁ 0) (hq hpd)]
    | holder i =>
      simp only [EnergyComponent.value, (h₁ i) (hq hpd.1), (h₁ i) (hq hpd.2.1)]
    | grow i => simp only [EnergyComponent.value, (h₁ i) (hq hpd)]
    | scalar k => simp only [EnergyComponent.value, scalarFunctional_congr h₁ h k]
  · unfold outerEnergy
    refine iSup_congr fun j ↦ iSup_congr fun x ↦ iSup_congr fun hx ↦ ?_
    rw [show W₁.xi x = W₁'.xi x from (h₁ 2) (hq hx.1)]

/-- The states of two pairs of fields that agree on the closed upper half-plane agree there. -/
theorem ofScalars_component_eqOn {ω ω' θ θ' : ℝ^2 → ℝ} (hω : EqOn ω ω' {x | 0 ≤ x 1})
    (hθ : EqOn θ θ' {x | 0 ≤ x 1}) (j : Fin 3) :
    EqOn ((PerturbationState.ofScalars ω θ).component j)
      ((PerturbationState.ofScalars ω' θ').component j) {x | 0 ≤ x 1} := fun x hx ↦ by
  fin_cases j
  · exact hω hx
  · exact partialDerivWithin_congr 0 hθ hx
  · exact partialDerivWithin_congr 1 hθ hx

/-! ### The profile streams and the history -/

open scoped Classical in
/-- The rescaled stream functions `Ψ̄(t)` of the truncated profile at the scales `C_l(t)`, where
they exist (zero otherwise). -/
def profileStreams (P : FrozenProfile) (χ : ℝ → ℝ) (ν : ℝ) (scale : ℝ → ℝ) (t : ℝ) :
    ℝ^2 → ℝ :=
  if h : ∃ φ, IsRescaledStream (scale t) (truncatedProfile P χ ν).1 φ then h.choose else 0

/-- When the vorticity of the truncated profile has a rescaled stream function at the scale
`C_l(t)`, the function `profileStreams` at time `t` is one. -/
theorem isRescaledStream_profileStreams {P : FrozenProfile} {χ : ℝ → ℝ} {ν : ℝ}
    {scale : ℝ → ℝ} {t : ℝ} (h : ∃ φ, IsRescaledStream (scale t) (truncatedProfile P χ ν).1 φ) :
    IsRescaledStream (scale t) (truncatedProfile P χ ν).1 (profileStreams P χ ν scale t) := by
  unfold profileStreams
  split_ifs
  exact h.choose_spec

/-- **The history of the normalized rescaling** of `Q` at the initial scale `C₀`, with the profile
streams of the truncation `(χ, ν)` and no split yet. -/
def wallHistory (P : FrozenProfile) (χ : ℝ → ℝ) (ν : ℝ) (Q : VorticityStreamFields)
    (J : Set ℝ) (C₀ : ℝ) : SplitHistory where
  sol := wallRescaledSolution Q J C₀
  scale := (wallRescaling Q J C₀).spatialScale
  cl := (wallRescaling Q J C₀).spatialRate
  cω := (wallRescaling Q J C₀).vorticityRate
  cθ := (wallRescaling Q J C₀).temperatureRate
  profileStream := profileStreams P χ ν (wallRescaling Q J C₀).spatialScale
  remainder := fun _ ↦ 0
  remainderStream := fun _ _ ↦ 0
  modeStream := fun _ _ ↦ 0
  horizon := 0

/-! ### Dilations keep the symmetry -/

/-- Dilations and amplitudes keep the oddness in `x`. -/
theorem IsTangentiallyOdd.const_mul_comp_smul {f : ℝ^2 → ℝ} (hf : IsTangentiallyOdd f) (A : ℝ)
    {L : ℝ} (hL : 0 < L) : IsTangentiallyOdd (fun x ↦ A * f (L • x)) := fun x hx ↦ by
  have hsm : coordinateReflection (0 : Fin 2) (L • x) = L • coordinateReflection (0 : Fin 2) x :=
    (coordinateReflectionLinearIsometryEquiv (0 : Fin 2)).map_smul L x
  have hy : 0 ≤ (L • x) 1 := by
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact mul_nonneg hL.le hx
  change A * f (L • coordinateReflection (0 : Fin 2) x) = -(A * f (L • x))
  rw [← hsm, hf _ hy, mul_neg]

/-- Dilations and amplitudes keep the evenness in `x`. -/
theorem IsTangentiallyEven.const_mul_comp_smul {f : ℝ^2 → ℝ} (hf : IsTangentiallyEven f) (A : ℝ)
    {L : ℝ} (hL : 0 < L) : IsTangentiallyEven (fun x ↦ A * f (L • x)) := fun x hx ↦ by
  have hsm : coordinateReflection (0 : Fin 2) (L • x) = L • coordinateReflection (0 : Fin 2) x :=
    (coordinateReflectionLinearIsometryEquiv (0 : Fin 2)).map_smul L x
  have hy : 0 ≤ (L • x) 1 := by
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact mul_nonneg hL.le hx
  change A * f (L • coordinateReflection (0 : Fin 2) x) = A * f (L • x)
  rw [← hsm, hf _ hy]

/-! ### Admissibility -/

namespace IsWallNormalizationSetting

variable {Q : VorticityStreamFields} {v : ℝ → ℝ^2 → ℝ^2} {Tp : ℝ≥0∞} {J : Set ℝ}
  (h : IsWallNormalizationSetting Q v Tp J) {C₀ : ℝ} (hC₀ : 0 < C₀)
include h hC₀

omit hC₀ in
/-- The rescaled vorticity slice is the dilation of the physical one at the clock time. -/
theorem vorticity_slice_eq {σ : ℝ} (hσ : σ ∈ wallRescaledTimes Q J ∩ Ici 0) :
    (fun x ↦ (wallRescaledSolution Q J C₀).vorticity x σ) =
      fun x ↦ (wallRescaling Q J C₀).vorticityScale σ *
        Q.vorticity ((wallRescaling Q J C₀).spatialScale σ • x)
          ((wallRescaling Q J C₀).physicalTime σ) := by
  have ht := h.physicalTime_mem_lifeSpan (C₀ := C₀) hσ.1 hσ.2
  funext x
  rw [vorticity_wallRescaledSolution, Q.reflectTimeZero_vorticity ht.1]

omit hC₀ in
/-- The rescaled temperature slice is the dilation of the physical one at the clock time. -/
theorem temperature_slice_eq {σ : ℝ} (hσ : σ ∈ wallRescaledTimes Q J ∩ Ici 0) :
    (fun x ↦ (wallRescaledSolution Q J C₀).temperature x σ) =
      fun x ↦ (wallRescaling Q J C₀).temperatureScale σ *
        Q.temperature ((wallRescaling Q J C₀).spatialScale σ • x)
          ((wallRescaling Q J C₀).physicalTime σ) := by
  have ht := h.physicalTime_mem_lifeSpan (C₀ := C₀) hσ.1 hσ.2
  funext x
  rw [temperature_wallRescaledSolution, Q.reflectTimeZero_temperature ht.1]

/-- **The rescaled slices are smooth families** of the orders of the physical ones. -/
theorem isSmoothFamilyOn_rescaled {m : ℕ} {f : ℝ^2 → ℝ → ℝ} {A : ℝ → ℝ}
    (hf : IsSmoothFamilyOn m (fun s x ↦ f x s) (lifeSpan Tp))
    (hA : ContinuousOn A (wallRescaledTimes Q J)) :
    IsSmoothFamilyOn m (fun σ x ↦ A σ * f ((wallRescaling Q J C₀).spatialScale σ • x)
      ((wallRescaling Q J C₀).physicalTime σ)) (wallRescaledTimes Q J ∩ Ici 0) := by
  have htime : IsSmoothFamilyOn m (fun σ x ↦ f x ((wallRescaling Q J C₀).physicalTime σ))
      (wallRescaledTimes Q J ∩ Ici 0) :=
    hf.comp_time ((h.contDiffOn_physicalTime hC₀).continuousOn.mono inter_subset_left)
      fun σ hσ ↦ h.physicalTime_mem_lifeSpan hσ.1 hσ.2
  have hdil : IsSmoothFamilyOn m (fun σ (x : ℝ^2) ↦ (wallRescaling Q J C₀).spatialScale σ • x)
      (wallRescaledTimes Q J ∩ Ici 0) :=
    isSmoothFamilyOn_id.smul_continuousOn
      ((h.continuousOn_spatialScale hC₀).mono inter_subset_left)
  exact ((htime.comp hdil).smul_continuousOn (hA.mono inter_subset_left)).congr fun _ _ ↦ rfl

/-- **The rescaled particle field is a particle field of the rescaled system** on the life span
`[0, T)` of the rescaled times, for a `C²` cutoff `ζ` between the balls of radii `1/8` and `1/4`:
it is Lipschitz (`exists_isLipschitzFieldOn_rescaledParticleField`), a smooth family of order two
(the physical particle field composed with the clock and the dilation), tangent to the wall
(`rescaledParticleField_tangent`) and to the line `x = 0` (where `ζ ≠ 0` the physical particle
field is the velocity of an odd stream function), and equal to the transport field inside the
disc of radius `1 / (8 C_l)`, where `ζ = 1` (`smul_particle_eq_rescaledVelocity`). -/
theorem isRescaledParticleField {T : ℝ≥0∞} (hlife : lifeSpan T = wallRescaledTimes Q J ∩ Ici 0)
    {ζ : ℝ^2 → ℝ} (hζ : IsBallCutoff ζ (1 / 8) (1 / 4)) (hζs : ContDiff ℝ 2 ζ) :
    IsRescaledParticleField (wallRescaledSolution Q J C₀) (wallRescaling Q J C₀).spatialScale
      (wallRescaling Q J C₀).spatialRate T (rescaledParticleField (wallRescaling Q J C₀) v ζ) := by
  set D := wallRescaling Q J C₀
  have hmem {σ : ℝ} (hσ : σ ∈ lifeSpan T) : σ ∈ wallRescaledTimes Q J ∩ Ici 0 := hlife ▸ hσ
  have hL {σ : ℝ} (hσ : σ ∈ lifeSpan T) : 0 < D.spatialScale σ :=
    (h.satisfiesDynamicRescalingLawsAt hC₀ (hmem hσ).1).spatialScale_pos
  have hIcc {t₁ : ℝ} (ht₁ : t₁ ∈ lifeSpan T) : Icc 0 t₁ ⊆ wallRescaledTimes Q J :=
    h.ordConnected_wallRescaledTimes.out h.zero_mem_wallRescaledTimes (hmem ht₁).1
  refine ⟨fun t₁ ht₁ ↦ h.exists_isLipschitzFieldOn_rescaledParticleField hC₀ hζ (by norm_num)
      (hIcc ht₁) (hmem ht₁).2, fun t₁ ht₁ ↦ ?_,
    fun σ hσ x hx ↦ h.rescaledParticleField_tangent ζ (hmem hσ) hx,
    fun σ hσ x hx1 hx0 ↦ ?_, fun σ hσ x hx hxr ↦ ?_⟩
  · -- a smooth family of order two
    have hsub := hIcc ht₁
    have ht₁m : t₁ ∈ wallRescaledTimes Q J := hsub ⟨(hmem ht₁).2, le_rfl⟩
    have htp := h.physicalTime_mem_lifeSpan (C₀ := C₀) ht₁m (hmem ht₁).2
    have hmono := h.strictMonoOn_physicalTime hC₀
    have hmaps : MapsTo D.physicalTime (Icc 0 t₁) (Icc 0 (D.physicalTime t₁)) := fun σ hσ ↦
      ⟨h.physicalTime_nonneg (hsub hσ) hσ.1, hmono.monotoneOn (hsub hσ) ht₁m hσ.2⟩
    have hcl : ContinuousOn D.spatialRate (Icc 0 t₁) :=
      (h.continuousOn_spatialRate (C₀ := C₀)).mono hsub
    have hCl : ContinuousOn D.spatialScale (Icc 0 t₁) := (h.continuousOn_spatialScale hC₀).mono hsub
    have hCω : ContinuousOn D.vorticityScale (Icc 0 t₁) :=
      (h.continuousOn_vorticityScale hC₀).mono hsub
    have htc : ContinuousOn D.physicalTime (Icc 0 t₁) :=
      (h.contDiffOn_physicalTime hC₀).continuousOn.mono hsub
    have hdil : IsSmoothFamilyOn 2 (fun σ (x : ℝ^2) ↦ D.spatialScale σ • x) (Icc 0 t₁) :=
      isSmoothFamilyOn_id.smul_continuousOn hCl
    have hv := ((h.particle.smooth _ htp).comp_time htc hmaps).comp hdil
    have hz := (isSmoothFamilyOn_const (I := Icc 0 t₁) hζs).comp hdil
    have hprod := hz.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hv
    have hdiv : ContinuousOn (fun σ ↦ D.vorticityScale σ / D.spatialScale σ) (Icc 0 t₁) :=
      hCω.div hCl fun σ hσ ↦
        ((h.satisfiesDynamicRescalingLawsAt hC₀ (hsub hσ)).spatialScale_pos).ne'
    exact ((isSmoothFamilyOn_id.smul_continuousOn hcl).add
      (hprod.smul_continuousOn hdiv)).congr fun _ _ ↦ rfl
  · -- tangency to the line `x = 0`
    have ht := h.physicalTime_mem_lifeSpan (C₀ := C₀) (hmem hσ).1 (hmem hσ).2
    have hLσ := hL hσ
    simp only [rescaledParticleField, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx0,
      mul_zero, zero_add]
    by_cases hr : ‖D.spatialScale σ • x‖ < 1 / 4
    · have hy1 : 0 ≤ (D.spatialScale σ • x) 1 := by
        simp only [PiLp.smul_apply, smul_eq_mul]
        exact mul_nonneg hLσ.le hx1
      have hy0 : (D.spatialScale σ • x) 0 = 0 := by simp [hx0]
      have hst := h.solution.stream _ ht
      rw [h.particle.eq_velocity _ ht _ hy1 hr, rescaledVelocity_apply_zero_eq_zero hst.odd
        (hst.contDiff.differentiable (by norm_num) _) hy0 hy1]
      ring
    · rw [hζ.eq_zero _ (not_lt.mp hr)]
      ring
  · -- the transport field inside the disc of radius `1 / (8 C_l)`
    have hLσ := hL hσ
    have hζ1 : ζ (D.spatialScale σ • x) = 1 := by
      refine hζ.eq_one _ ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hLσ]
      rw [lt_div_iff₀ (by positivity)] at hxr
      linarith
    have hxr' : ‖x‖ < 1 / (4 * D.spatialScale σ) := hxr.trans_le (by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith)
    rw [rescaledParticleField, hζ1, one_smul,
      h.smul_particle_eq_rescaledVelocity hC₀ (hmem hσ) hx hxr']
    rfl

/-- **The history of the normalized rescaling is admissible** on the life span `[0, T)` of the
rescaled times, given the facts of the local theory after the normalization. With it the
estimates for admissible histories apply to the solution of the local theory. Proof: each field
of `SplitHistory.IsAdmissible` is one of the hypotheses or follows from the formulas of the
rescaled slices; the profile streams exist because `8 C_l ν ≤ 1`, and the particle field is
`isRescaledParticleField`. -/
theorem isAdmissible_wallHistory {P : FrozenProfile} (hP : P.Spec) {χ : ℝ → ℝ}
    (hχ : IsTruncationCutoff χ) {ν S₀ : ℝ} (hν : 0 < ν) {k : ℕ} {α : ℝ≥0} {ω₀ θ₀ : ℝ^2 → ℝ}
    {T : ℝ≥0∞} (hk : 5 ≤ k) (hα : 0 < α) (hα1 : α < 1) (hd : IsAdmissibleData ν S₀ k α ω₀ θ₀)
    (hT : 0 < T) (hlife : lifeSpan T = wallRescaledTimes Q J ∩ Ici 0)
    (hinit : HasInitialData (wallRescaledSolution Q J C₀) ω₀ θ₀)
    (hcl : ∀ σ ∈ lifeSpan T, (wallRescaling Q J C₀).spatialRate σ = P.spatialRate)
    (hE : modifiedEnergy ν (PerturbationState.ofScalars
      (fun x ↦ ω₀ x - (truncatedProfile P χ ν).1 x)
      (fun x ↦ θ₀ x - (truncatedProfile P χ ν).2 x)) < ENNReal.ofReal energyThreshold)
    (hsmall : 8 * C₀ * ν ≤ 1)
    (hscale : ∀ σ ∈ lifeSpan T, (wallRescaling Q J C₀).spatialScale σ ≤ C₀)
    (hslices : HasWallSlicesOn k α Q Tp)
    (hjω : ∀ j ≤ k, ContinuousOn
      (fun p : ℝ^2 × ℝ ↦ iteratedFDeriv ℝ j (fun y ↦ Q.vorticity y p.2) p.1)
      (univ ×ˢ lifeSpan Tp))
    (hjθ : ∀ j ≤ k + 1, ContinuousOn
      (fun p : ℝ^2 × ℝ ↦ iteratedFDeriv ℝ j (fun y ↦ Q.temperature y p.2) p.1)
      (univ ×ˢ lifeSpan Tp))
    (hsym : ∀ t ∈ lifeSpan Tp, IsTangentiallyOdd (fun x ↦ Q.vorticity x t) ∧
      IsTangentiallyEven (fun x ↦ Q.temperature x t)) :
    (wallHistory P χ ν Q J C₀).IsAdmissible P χ ν S₀ k α ω₀ θ₀ T := by
  set D := wallRescaling Q J C₀
  have hsol := h.isRescaledSolutionOn hC₀
  have hmem {σ : ℝ} (hσ : σ ∈ lifeSpan T) : σ ∈ wallRescaledTimes Q J ∩ Ici 0 := hlife ▸ hσ
  have hL {σ : ℝ} (hσ : σ ∈ lifeSpan T) : 0 < D.spatialScale σ := hsol.scale_pos σ (hmem hσ)
  have htp {σ : ℝ} (hσ : σ ∈ lifeSpan T) : D.physicalTime σ ∈ lifeSpan Tp :=
    h.physicalTime_mem_lifeSpan (hmem hσ).1 (hmem hσ).2
  -- the smooth families of the physical slices
  have hωf : IsSmoothFamilyOn k (fun s x ↦ Q.vorticity x s) (lifeSpan Tp) :=
    isSmoothFamilyOn_of_continuousOn_iteratedFDeriv
      (fun t ht ↦ hslices.contDiff_vorticity ht) hjω
  have hθf : IsSmoothFamilyOn (k + 1) (fun s x ↦ Q.temperature x s) (lifeSpan Tp) :=
    isSmoothFamilyOn_of_continuousOn_iteratedFDeriv
      (fun t ht ↦ hslices.contDiff_temperature ht) hjθ
  have hωr := (h.isSmoothFamilyOn_rescaled hC₀ hωf (h.continuousOn_vorticityScale hC₀)).congr
    fun σ hσ ↦ (h.vorticity_slice_eq hσ).symm
  have hθr := (h.isSmoothFamilyOn_rescaled hC₀ hθf (h.continuousOn_temperatureScale hC₀)).congr
    fun σ hσ ↦ (h.temperature_slice_eq hσ).symm
  have hswap {F : Type} [TopologicalSpace F] {G : ℝ × ℝ^2 → F}
      (hG : ContinuousOn G ((wallRescaledTimes Q J ∩ Ici 0) ×ˢ univ)) :
      ContinuousOn (fun p : ℝ^2 × ℝ ↦ G (p.2, p.1)) (univ ×ˢ lifeSpan T) :=
    hG.comp continuous_swap.continuousOn fun p hp ↦ ⟨hmem hp.2, mem_univ _⟩
  refine
    { cutoff := hχ
      order := hk
      exponent_pos := hα
      exponent_lt := hα1
      data := hd
      lifeSpan_pos := hT
      solution := hlife ▸ hsol
      initial := hinit
      spatialRate := hcl
      energy_lt := ?_
      profileStream := fun t ht ↦ ?_
      slices := fun t ht ↦ ?_
      symmetric := fun t ht ↦ ?_
      jets := ⟨fun j hj ↦ hswap (hωr.continuousOn_iteratedFDeriv (hj.trans (by omega))),
        fun j hj ↦ hswap (hθr.continuousOn_iteratedFDeriv (hj.trans (by omega)))⟩
      particleField := ?_ }
  · -- the initial energy sees the closed upper half-plane only
    refine lt_of_eq_of_lt ?_ hE
    rw [modifiedEnergy_eq_modifiedEnergy₄, modifiedEnergy_eq_modifiedEnergy₄]
    have hc := ofScalars_component_eqOn
      (ω := fun x ↦ (wallRescaledSolution Q J C₀).vorticity x 0 - (truncatedProfile P χ ν).1 x)
      (ω' := fun x ↦ ω₀ x - (truncatedProfile P χ ν).1 x)
      (θ := fun x ↦ (wallRescaledSolution Q J C₀).temperature x 0 - (truncatedProfile P χ ν).2 x)
      (θ' := fun x ↦ θ₀ x - (truncatedProfile P χ ν).2 x)
      (fun x hx ↦ by simp only [(hinit x hx).1]) (fun x hx ↦ by simp only [(hinit x hx).2])
    exact modifiedEnergy₄_congr hc hc
  · -- the profile streams
    have h8 : 8 * D.spatialScale t * ν ≤ 1 := by
      have := mul_le_mul_of_nonneg_right (hscale t ht) hν.le
      nlinarith
    exact isRescaledStream_profileStreams
      (exists_isRescaledStream_truncatedProfile hP hχ hν (hL ht) h8)
  · -- the Hölder classes of the slices
    obtain ⟨ρ, -, hρ⟩ := hslices _ (htp ht)
    have hw := hρ _ ⟨(htp ht).1, le_rfl⟩
    refine ⟨?_, ?_⟩
    · change IsHolderClass k α (fun x ↦ (wallRescaledSolution Q J C₀).vorticity x t)
      rw [h.vorticity_slice_eq (hmem ht)]
      exact hw.vorticity_holder.const_mul_comp_smul _ (hL ht)
    · change IsHolderClass (k + 1) α (fun x ↦ (wallRescaledSolution Q J C₀).temperature x t)
      rw [h.temperature_slice_eq (hmem ht)]
      exact hw.temperature_holder.const_mul_comp_smul _ (hL ht)
  · -- the symmetry of the slices
    obtain ⟨hodd, heven⟩ := hsym _ (htp ht)
    refine ⟨?_, ?_⟩
    · change IsTangentiallyOdd (fun x ↦ (wallRescaledSolution Q J C₀).vorticity x t)
      rw [h.vorticity_slice_eq (hmem ht)]
      exact IsTangentiallyOdd.const_mul_comp_smul hodd _ (hL ht)
    · change IsTangentiallyEven (fun x ↦ (wallRescaledSolution Q J C₀).temperature x t)
      rw [h.temperature_slice_eq (hmem ht)]
      exact IsTangentiallyEven.const_mul_comp_smul heven _ (hL ht)
  · -- the particle field
    obtain ⟨ζ, hζ, hζs⟩ := exists_isBallCutoff (E := ℝ^2) (ρ₂ := 1 / 8) (ρ₃ := 1 / 4)
      (by norm_num) (by norm_num)
    exact ⟨_, h.isRescaledParticleField hC₀ hlife hζ (contDiff_infty.mp hζs 2)⟩

end IsWallNormalizationSetting

end Euler.BoundaryBlowup
