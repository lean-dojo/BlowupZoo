/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Normalization.OriginJets
public import EulerBlowup.Boundary.Normalization.Scaling
public import EulerBlowup.Boundary.DynamicRescaling
public import PDE.Fluid.Boussinesq.VorticityStream.DynamicRescaling.PhysicalRates
public import PDE.Fluid.Boussinesq.VorticityStream.DynamicRescaling.Dilation
public import PDE.Fluid.Boussinesq.VorticityStream.DynamicRescaling.Inverse
public import PDE.Fluid.Boussinesq.HalfPlane.Normalized
public import PDE.Analysis.Calculus.TimeReflection
public import PDE.Analysis.Calculus.Deriv.ContDiffOne
import BoussinesqBlowup.Boundary.FiniteRank.Operator

/-!
# The normalized dynamic rescaling of a solution near the wall

## Motivation

The rescaled system (6.13) of Part I has free rates `c_l`, `c_ω`, and the normalization (6.69)
fixes them by derivatives of the rescaled solution at the wall point. How is a solution of the
Euler system near the wall turned into a solution of the rescaled system with this
normalization? The rates depend on the solution that they rescale, so the rescaling has to be
built from the physical solution (step 1 of the Euler outline, the normalized dynamic rescaling
equations; question `bb-steps`).

## The idea

Let `P` be a solution of the physical system near the wall (`IsWallSolutionOn`). The
normalization (6.69) fixes the rates of the dynamic rescaling by the rescaled solution:
`c_l = 2 θ̃_xx(0)/ω̃_x(0)`, `c_ω = c_l/2 + ũ_x(0)`. Since `ω̃_x(0) = C_ω C_l ω_x(0)`,
`θ̃_xx(0) = C_θ C_l² θ_xx(0)`, `ũ_x(0) = C_ω u_x(0)` and `C_θ C_l = C_ω²`, these are
`c_l = C_ω a` and `c_ω = C_ω b` with the physical rates

```text
a = 2 θ_xx(0)/ω_x(0),   b = θ_xx(0)/ω_x(0) + u_x(0)
```

at the physical time (`wallSpatialRate`, `wallVorticityRate`; the Euler term `(C_l/r) φ` of the
velocity does not change `u_x(0)`, `wallStrain`). They are evaluated at `max t 0`, so that they
are continuous on an open interval of physical times around `0` although the solution lives on
`[0, T)`. The rescaling `wallRescaling P J C₀` is `DynamicRescalingData.ofPhysicalRates J a b`
dilated by the initial scale `C₀` (`DynamicRescalingData.dilate`): `C_l(0) = C₀`, `C_ω(0) = 1`,
`C_θ(0) = 1/C₀`, `t(0) = 0`, the initial values of `DynamicRescalingData.ofRates C₀ c_l c_ω`.

The vorticity and the temperature are reflected across `t = 0` to first order
(`VorticityStreamFields.reflectTimeZero`) before the rescaling: the reflected fields are jointly
differentiable at `t = 0`, which the chain rule of the change of variables and the two-sided
time derivative at `τ = 0` of the rescaled class need, and they agree with `P` at `t ≥ 0`. The
rescaled fields (`wallRescaledSolution`) then solve the rescaled system (6.13) with the
normalization on the central cell at the rescaled times `σ ≥ 0` of `τ(J)`: the residuals of the
rescaled system are the scaled residuals of the physical system, which vanish.

## Main results

* `wallSpatialRate`, `wallVorticityRate`: the physical rates (definitions). `wallRescaling`,
  `wallRescaledTimes`, `wallRescaledSolution`: the rescaling, its rescaled times `τ(J)` and the
  rescaled fields (definitions, a **construction**).
* `IsWallNormalizationSetting`: the setting (definition): a solution with a particle field and
  smooth slices, and an open interval `J` of physical times around `0` on which
  `ω_x(0, max t 0)` does not vanish.
* `IsWallNormalizationSetting.satisfiesDynamicRescalingLawsAt`: the scale laws at every rescaled
  time of `τ(J)`, for **all** settings and `C₀ > 0`.
* `IsWallNormalizationSetting.isRescaledSolutionOn`: the rescaled fields solve the rescaled
  system (6.13) with the term `c_ω ω`, the scale law, the support in the half-disk
  `|x| < 1/(2 C_l)` and the normalization (6.69), at the nonnegative rescaled times (**all**
  settings and `C₀ > 0`). Its parts are `IsWallNormalizationSetting.regularity`,
  `IsWallNormalizationSetting.temperature_equation`,
  `IsWallNormalizationSetting.vorticity_equation`, `IsWallNormalizationSetting.stream`,
  `IsWallNormalizationSetting.eq_zero_of_le_norm` and `IsWallNormalizationSetting.normalization`.
* `IsWallNormalizationSetting.traces_wallRescaledSolution`: `ω̃_x(0) = C_ω C_l ω_x(0)`,
  `θ̃_xx(0) = C_θ C_l² θ_xx(0)` and `ũ_x(0) = C_ω u_x(0)` (**all** settings, at the nonnegative
  rescaled times).
* `IsWallNormalizationSetting.initialData`: `ω̃(x, 0) = ω(C₀ x, 0)` and `θ̃(x, 0) = θ(C₀ x, 0) / C₀`
  (**all** settings).
* `IsWallSolutionOn.temperatureResidual_reflectTimeZero`,
  `IsWallSolutionOn.vorticityResidual_reflectTimeZero`: the physical residuals of the reflected
  fields vanish on the central cell (**all** solutions of the physical system near the wall).

## Relations

The rescaling data `DynamicRescalingData.ofPhysicalRates` and its scale laws are from the
library. The residuals of the rescaled fields are computed in `DynamicRescaling.lean`
(`temperatureResidual_dynamicallyRescaledFields`,
`vorticityResidual_dynamicallyRescaledFields`). The dilation of the stream function and of its
velocity are `IsRescaledStream.const_mul_comp_smul`,
`partialDeriv_rescaledVelocity_const_mul_comp_smul` and `rescaledVelocity_eq_velocity`
(`Scaling.lean`). The strain and the continuity of the traces are from `OriginJets.lean`.

`Traces.lean` proves that the traces of the rescaled solution are constant, `Continuation.lean`
the continuation criterion, `ParticleField.lean` the support control, and `Existence.lean`
builds a setting from the local well-posedness. The modules of the folders `Stability` and
`Blowup` work with `wallRescaling`, `wallRescaledTimes` and `wallRescaledSolution` throughout.

## What stays open

The setting is a hypothesis here: `Existence.lean` constructs it. The rescaled times `τ(J)` are
not shown to be all of `[0, ∞)`.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.8)-(6.13) and (6.69).
-/

@[expose] public noncomputable section

open PDE (contDiffOn_one_of_hasDerivAt)

namespace Euler.BoundaryBlowup

open Set Filter Metric Boussinesq Boussinesq.BoundaryBlowup PDE.Common PDE.Analysis
open PDE (advectiveDerivative)
open PDE.Representations.Similarity (dynamicPullback)
open Boussinesq.HalfPlane (lifeSpan)
open scoped Topology NNReal ENNReal

set_option linter.missingDocs true

/-- The physical dilation rate `2 θ_xx(0)/ω_x(0)` of the normalization (6.69), at the time
`max t 0`. -/
def wallSpatialRate (P : VorticityStreamFields) (t : ℝ) : ℝ :=
  2 * temperatureXXAtOrigin P (max t 0) / vorticityXAtOrigin P (max t 0)

/-- The physical vorticity rate `θ_xx(0)/ω_x(0) + u_x(0)` of the normalization (6.69), at the
time `max t 0`. -/
def wallVorticityRate (P : VorticityStreamFields) (t : ℝ) : ℝ :=
  temperatureXXAtOrigin P (max t 0) / vorticityXAtOrigin P (max t 0) + wallStrain P (max t 0)

/-- The normalized dynamic rescaling of `P` on the physical times `J` with the initial spatial
scale `C₀`. -/
def wallRescaling (P : VorticityStreamFields) (J : Set ℝ) (C₀ : ℝ) : DynamicRescalingData :=
  (DynamicRescalingData.ofPhysicalRates J (wallSpatialRate P) (wallVorticityRate P)).dilate C₀

/-- The rescaled times `τ(J)` of the normalized rescaling. -/
def wallRescaledTimes (P : VorticityStreamFields) (J : Set ℝ) : Set ℝ :=
  DynamicRescalingData.rescaledClock (wallVorticityRate P) '' J

/-- The normalized rescaled solution: the dynamic rescaling of `P`, with the vorticity and the
temperature reflected across `t = 0`. -/
def wallRescaledSolution (P : VorticityStreamFields) (J : Set ℝ) (C₀ : ℝ) :
    VorticityStreamFields :=
  dynamicallyRescaledFields (wallRescaling P J C₀) P.reflectTimeZero

/-- The setting of the normalized rescaling: `P` is a solution of the physical system on
`[0, T)` with a particle field, its vorticity and temperature slices are smooth families of
orders two and three, its fields vanish on the closed upper half-plane outside the disk of radius
`1/2`, and `J` is an open interval of physical times around `0` whose nonnegative times lie in
`[0, T)`, on which the trace `ω_x(0, max t 0)` does not vanish. -/
structure IsWallNormalizationSetting (P : VorticityStreamFields) (v : ℝ → ℝ^2 → ℝ^2)
    (T : ℝ≥0∞) (J : Set ℝ) : Prop where
  /-- The physical system. -/
  solution : IsWallSolutionOn P (lifeSpan T)
  /-- The particle field. -/
  particle : IsWallParticleField P v T
  /-- The vorticity slices form a smooth family of order two. -/
  vorticity_smooth : IsSmoothFamilyOn 2 (fun s x ↦ P.vorticity x s) (lifeSpan T)
  /-- The temperature slices form a smooth family of order three. -/
  temperature_smooth : IsSmoothFamilyOn 3 (fun s x ↦ P.temperature x s) (lifeSpan T)
  /-- The fields vanish outside the disk of radius `1/2`. -/
  support : ∀ t ∈ lifeSpan T, IsWallSupportedAt P (1 / 2) t
  /-- The physical times `J` form an open set. -/
  isOpen : IsOpen J
  /-- The physical times `J` form an interval. -/
  ordConnected : J.OrdConnected
  /-- `0 ∈ J`. -/
  zero_mem : (0 : ℝ) ∈ J
  /-- The nonnegative times of `J` lie in the life span. -/
  subset : ∀ t ∈ J, 0 ≤ t → t ∈ lifeSpan T
  /-- The trace `ω_x(0, max t 0)` does not vanish on `J`. -/
  trace_ne_zero : ∀ t ∈ J, vorticityXAtOrigin P (max t 0) ≠ 0

namespace IsWallNormalizationSetting

variable {P : VorticityStreamFields} {v : ℝ → ℝ^2 → ℝ^2} {T : ℝ≥0∞} {J : Set ℝ}
  (h : IsWallNormalizationSetting P v T J)
include h

/-- The clamped times of `J` lie in the life span. -/
theorem max_mem {t : ℝ} (ht : t ∈ J) : max t 0 ∈ lifeSpan T := by
  rcases le_total 0 t with h0 | h0
  · rw [max_eq_left h0]
    exact h.subset t ht h0
  · rw [max_eq_right h0]
    exact h.subset 0 h.zero_mem le_rfl

/-- The trace `ω_x(0)` is continuous on the life span. -/
theorem continuousOn_vorticityXAtOrigin : ContinuousOn (vorticityXAtOrigin P) (lifeSpan T) :=
  continuousOn_vorticityXAtOrigin_of_isSmoothFamilyOn (h.vorticity_smooth.mono (by norm_num))

/-- The trace `θ_xx(0)` is continuous on the life span. -/
theorem continuousOn_temperatureXXAtOrigin :
    ContinuousOn (temperatureXXAtOrigin P) (lifeSpan T) :=
  continuousOn_temperatureXXAtOrigin_of_isSmoothFamilyOn (h.temperature_smooth.mono (by norm_num))

private theorem continuousOn_comp_max {f : ℝ → ℝ} (hf : ContinuousOn f (lifeSpan T)) :
    ContinuousOn (fun t ↦ f (max t 0)) J :=
  hf.comp (continuous_id.max continuous_const).continuousOn fun _ ht ↦ h.max_mem ht

/-- The physical dilation rate is continuous on `J`. -/
theorem continuousOn_wallSpatialRate : ContinuousOn (wallSpatialRate P) J :=
  (continuousOn_const.mul (h.continuousOn_comp_max h.continuousOn_temperatureXXAtOrigin)).div
    (h.continuousOn_comp_max h.continuousOn_vorticityXAtOrigin) h.trace_ne_zero

/-- The physical vorticity rate is continuous on `J`. -/
theorem continuousOn_wallVorticityRate : ContinuousOn (wallVorticityRate P) J :=
  ((h.continuousOn_comp_max h.continuousOn_temperatureXXAtOrigin).div
    (h.continuousOn_comp_max h.continuousOn_vorticityXAtOrigin) h.trace_ne_zero).add
    (h.continuousOn_comp_max (continuousOn_wallStrain h.solution h.particle))

/-- The rescaled times `τ(J)` form an open set. -/
theorem isOpen_wallRescaledTimes : IsOpen (wallRescaledTimes P J) :=
  DynamicRescalingData.isOpen_image_rescaledClock h.isOpen h.ordConnected h.zero_mem
    h.continuousOn_wallVorticityRate

/-- The rescaled time is continuous on `J`. -/
theorem continuousOn_rescaledClock :
    ContinuousOn (DynamicRescalingData.rescaledClock (wallVorticityRate P)) J :=
  fun _ ht ↦ (DynamicRescalingData.hasStrictDerivAt_rescaledClock h.isOpen h.ordConnected
    h.zero_mem h.continuousOn_wallVorticityRate ht).hasDerivAt.continuousAt.continuousWithinAt

/-- The rescaled times `τ(J)` form an interval. -/
theorem ordConnected_wallRescaledTimes : (wallRescaledTimes P J).OrdConnected :=
  (h.ordConnected.isPreconnected.image _ h.continuousOn_rescaledClock).ordConnected

/-- `0` is a rescaled time. -/
theorem zero_mem_wallRescaledTimes : (0 : ℝ) ∈ wallRescaledTimes P J :=
  ⟨0, h.zero_mem, DynamicRescalingData.rescaledClock_zero _⟩

omit h in
/-- The clock maps the rescaled times into `J`. -/
theorem physicalTime_mem {C₀ σ : ℝ} (hσ : σ ∈ wallRescaledTimes P J) :
    (wallRescaling P J C₀).physicalTime σ ∈ J :=
  DynamicRescalingData.physicalTime_ofPhysicalRates_mem (a := wallSpatialRate P) hσ

/-- **The scale laws** at every rescaled time of `τ(J)`, for `C₀ > 0`: `t' = C_ω`,
`C_ω' = c_ω C_ω`, `C_l' = -c_l C_l`, `C_θ' = c_θ C_θ`, `C_θ C_l = C_ω²` and `c_θ = c_l + 2 c_ω`,
with `C_l > 0`. Every later statement about the rescaling uses them. Proof: the laws of the
rescaling built from continuous physical rates on an open interval, dilated by the initial
scale `C₀`. -/
theorem satisfiesDynamicRescalingLawsAt {C₀ : ℝ} (hC₀ : 0 < C₀) {σ : ℝ}
    (hσ : σ ∈ wallRescaledTimes P J) :
    SatisfiesDynamicRescalingLawsAt (wallRescaling P J C₀) σ :=
  (DynamicRescalingData.satisfiesDynamicRescalingLawsAt_ofPhysicalRates h.isOpen h.ordConnected
    h.zero_mem h.continuousOn_wallSpatialRate h.continuousOn_wallVorticityRate hσ).dilate hC₀

/-- The clock starts at `0`. -/
theorem physicalTime_zero (C₀ : ℝ) : (wallRescaling P J C₀).physicalTime 0 = 0 :=
  DynamicRescalingData.physicalTime_ofPhysicalRates_zero (a := wallSpatialRate P) h.isOpen
    h.ordConnected h.zero_mem h.continuousOn_wallVorticityRate

/-- The initial vorticity scale is `1`. -/
theorem vorticityScale_zero (C₀ : ℝ) : (wallRescaling P J C₀).vorticityScale 0 = 1 := by
  change DynamicRescalingData.physicalVorticityScale (wallVorticityRate P)
    ((wallRescaling P J C₀).physicalTime 0) = 1
  rw [h.physicalTime_zero, DynamicRescalingData.physicalVorticityScale_zero]

/-- The initial spatial scale is `C₀`. -/
theorem spatialScale_zero (C₀ : ℝ) : (wallRescaling P J C₀).spatialScale 0 = C₀ := by
  change C₀ * DynamicRescalingData.physicalSpatialScale (wallSpatialRate P)
    ((wallRescaling P J C₀).physicalTime 0) = C₀
  rw [h.physicalTime_zero, DynamicRescalingData.physicalSpatialScale_zero, mul_one]

/-- The initial temperature scale is `1 / C₀`. -/
theorem temperatureScale_zero (C₀ : ℝ) : (wallRescaling P J C₀).temperatureScale 0 = 1 / C₀ := by
  change DynamicRescalingData.physicalVorticityScale (wallVorticityRate P)
      ((wallRescaling P J C₀).physicalTime 0) ^ 2 /
    DynamicRescalingData.physicalSpatialScale (wallSpatialRate P)
      ((wallRescaling P J C₀).physicalTime 0) / C₀ = 1 / C₀
  rw [h.physicalTime_zero, DynamicRescalingData.physicalVorticityScale_zero,
    DynamicRescalingData.physicalSpatialScale_zero]
  ring

/-- At rescaled times `σ ≥ 0` of `τ(J)` the physical time is nonnegative. -/
theorem physicalTime_nonneg {C₀ σ : ℝ} (hσ : σ ∈ wallRescaledTimes P J) (hσ0 : 0 ≤ σ) :
    0 ≤ (wallRescaling P J C₀).physicalTime σ := by
  have hmono := DynamicRescalingData.strictMonoOn_rescaledClock h.isOpen h.ordConnected h.zero_mem
    h.continuousOn_wallVorticityRate
  rw [← hmono.le_iff_le h.zero_mem (physicalTime_mem hσ),
    DynamicRescalingData.rescaledClock_zero]
  exact (DynamicRescalingData.rescaledClock_physicalTime_ofPhysicalRates
      (a := wallSpatialRate P) hσ).symm ▸ hσ0

/-- At rescaled times `σ ≥ 0` of `τ(J)` the physical time lies in the life span. -/
theorem physicalTime_mem_lifeSpan {C₀ σ : ℝ} (hσ : σ ∈ wallRescaledTimes P J) (hσ0 : 0 ≤ σ) :
    (wallRescaling P J C₀).physicalTime σ ∈ lifeSpan T :=
  h.subset _ (physicalTime_mem hσ) (h.physicalTime_nonneg hσ hσ0)

end IsWallNormalizationSetting

/-! ### The reflected physical fields -/

section Reflected

variable {P : VorticityStreamFields} {T : ℝ≥0∞}

/-- The times before a time of the life span lie in the life span. -/
theorem Ico_subset_lifeSpan {q : ℝ} (hq : q ∈ lifeSpan T) : Ico 0 q ⊆ lifeSpan T :=
  fun _ hs ↦ ⟨hs.1, (ENNReal.ofReal_le_ofReal hs.2.le).trans_lt hq.2⟩

/-- The reflected vorticity is jointly differentiable at the times of the life span. -/
theorem IsWallSolutionOn.differentiableAt_reflectTimeZero_vorticity
    (hsol : IsWallSolutionOn P (lifeSpan T)) {t : ℝ} (ht : t ∈ lifeSpan T) (y : ℝ^2) :
    DifferentiableAt ℝ (Function.uncurry P.reflectTimeZero.vorticity) (y, t) := by
  obtain ⟨q, hq, htq⟩ := exists_gt_mem_lifeSpan ht
  exact differentiableAt_reflectTimeZero_of_Ico
    ((hsol.regularity.vorticity_contDiffOn.differentiableOn (by norm_num)).mono
      (prod_mono subset_rfl (Ico_subset_lifeSpan hq))) ⟨ht.1, htq⟩

/-- The reflected temperature is jointly differentiable at the times of the life span. -/
theorem IsWallSolutionOn.differentiableAt_reflectTimeZero_temperature
    (hsol : IsWallSolutionOn P (lifeSpan T)) {t : ℝ} (ht : t ∈ lifeSpan T) (y : ℝ^2) :
    DifferentiableAt ℝ (Function.uncurry P.reflectTimeZero.temperature) (y, t) := by
  obtain ⟨q, hq, htq⟩ := exists_gt_mem_lifeSpan ht
  exact differentiableAt_reflectTimeZero_of_Ico
    ((hsol.regularity.temperature_contDiffOn.differentiableOn (by norm_num)).mono
      (prod_mono subset_rfl (Ico_subset_lifeSpan hq))) ⟨ht.1, htq⟩

/-- The time derivatives of the reflected vorticity at the times of the life span. -/
theorem IsWallSolutionOn.deriv_reflectTimeZero_vorticity
    (hsol : IsWallSolutionOn P (lifeSpan T)) {t : ℝ} (ht : t ∈ lifeSpan T) (y : ℝ^2) :
    deriv (fun s ↦ P.reflectTimeZero.vorticity y s) t = deriv (fun s ↦ P.vorticity y s) t :=
  deriv_reflectTimeZero ht.1 (hsol.regularity.vorticity_differentiableAt_time ht)

/-- The time derivatives of the reflected temperature at the times of the life span. -/
theorem IsWallSolutionOn.deriv_reflectTimeZero_temperature
    (hsol : IsWallSolutionOn P (lifeSpan T)) {t : ℝ} (ht : t ∈ lifeSpan T) (y : ℝ^2) :
    deriv (fun s ↦ P.reflectTimeZero.temperature y s) t =
      deriv (fun s ↦ P.temperature y s) t :=
  deriv_reflectTimeZero ht.1 (hsol.regularity.temperature_differentiableAt_time ht)

/-- The reflected slices at nonnegative times. -/
theorem reflectTimeZero_vorticity_slice {t : ℝ} (ht : 0 ≤ t) :
    (fun y ↦ P.reflectTimeZero.vorticity y t) = fun y ↦ P.vorticity y t :=
  funext fun y ↦ P.reflectTimeZero_vorticity ht y

/-- The reflected slices at nonnegative times. -/
theorem reflectTimeZero_temperature_slice {t : ℝ} (ht : 0 ≤ t) :
    (fun y ↦ P.reflectTimeZero.temperature y t) = fun y ↦ P.temperature y t :=
  funext fun y ↦ P.reflectTimeZero_temperature ht y

/-- **The physical temperature residual of the reflected fields vanishes** on the central cell
at the times of the life span. -/
theorem IsWallSolutionOn.temperatureResidual_reflectTimeZero
    (hsol : IsWallSolutionOn P (lifeSpan T)) {t : ℝ} (ht : t ∈ lifeSpan T) {y : ℝ^2}
    (hy : y ∈ rescaledDomain 1) :
    temperatureResidual P.reflectTimeZero (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) y t = 0 := by
  have he := hsol.temperature_equation t ht y hy
  have hu : (fun z ↦ transportVelocity P.reflectTimeZero 1 0 z t) =
      rescaledVelocity 1 (fun q ↦ P.streamFunction q t) := by
    rw [rescaledVelocity_eq_velocity]
    funext z
    simp only [transportVelocity, zero_smul, zero_add]
    rfl
  unfold temperatureResidual
  rw [hsol.deriv_reflectTimeZero_temperature ht y, reflectTimeZero_temperature_slice ht.1, hu, he,
    zero_mul, sub_zero]

/-- **The physical vorticity residual of the reflected fields vanishes** on the central cell at
the times of the life span. -/
theorem IsWallSolutionOn.vorticityResidual_reflectTimeZero
    (hsol : IsWallSolutionOn P (lifeSpan T)) {t : ℝ} (ht : t ∈ lifeSpan T) {y : ℝ^2}
    (hy : y ∈ rescaledDomain 1) :
    vorticityResidual P.reflectTimeZero (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) y t = 0 := by
  have he := hsol.vorticity_equation t ht y hy
  have hu : (fun z ↦ transportVelocity P.reflectTimeZero 1 0 z t) =
      rescaledVelocity 1 (fun q ↦ P.streamFunction q t) := by
    rw [rescaledVelocity_eq_velocity]
    funext z
    simp only [transportVelocity, zero_smul, zero_add]
    rfl
  unfold vorticityResidual
  rw [hsol.deriv_reflectTimeZero_vorticity ht y, reflectTimeZero_vorticity_slice ht.1,
    reflectTimeZero_temperature_slice ht.1, hu, he, zero_mul, zero_add]
  change _ - (∂[(0 : Fin 2)] (fun y ↦ P.temperature y t)) y / radius 1 y ^ 4 = 0
  ring

end Reflected

/-! ### The rescaled solution -/

namespace IsWallNormalizationSetting

variable {P : VorticityStreamFields} {v : ℝ → ℝ^2 → ℝ^2} {T : ℝ≥0∞} {J : Set ℝ}
  (h : IsWallNormalizationSetting P v T J) {C₀ : ℝ} (hC₀ : 0 < C₀)
include h hC₀

/-- The vorticity scale is continuous on `τ(J)`. -/
theorem continuousOn_vorticityScale :
    ContinuousOn (wallRescaling P J C₀).vorticityScale (wallRescaledTimes P J) :=
  fun _ hσ ↦ (h.satisfiesDynamicRescalingLawsAt hC₀ hσ).vorticityScale_hasDerivAt.continuousAt
    |>.continuousWithinAt

/-- The spatial scale is continuous on `τ(J)`. -/
theorem continuousOn_spatialScale :
    ContinuousOn (wallRescaling P J C₀).spatialScale (wallRescaledTimes P J) :=
  fun _ hσ ↦ (h.satisfiesDynamicRescalingLawsAt hC₀ hσ).spatialScale_hasDerivAt.continuousAt
    |>.continuousWithinAt

/-- The temperature scale is continuous on `τ(J)`. -/
theorem continuousOn_temperatureScale :
    ContinuousOn (wallRescaling P J C₀).temperatureScale (wallRescaledTimes P J) :=
  fun _ hσ ↦ (h.satisfiesDynamicRescalingLawsAt hC₀ hσ).temperatureScale_hasDerivAt.continuousAt
    |>.continuousWithinAt

omit hC₀ in
/-- The dilation rate is continuous on `τ(J)`. -/
theorem continuousOn_spatialRate :
    ContinuousOn (wallRescaling P J C₀).spatialRate (wallRescaledTimes P J) :=
  DynamicRescalingData.continuousOn_spatialRate_ofPhysicalRates h.isOpen h.ordConnected
    h.zero_mem h.continuousOn_wallSpatialRate h.continuousOn_wallVorticityRate

omit hC₀ in
/-- The vorticity rate is continuous on `τ(J)`. -/
theorem continuousOn_vorticityRate :
    ContinuousOn (wallRescaling P J C₀).vorticityRate (wallRescaledTimes P J) :=
  DynamicRescalingData.continuousOn_vorticityRate_ofPhysicalRates (a := wallSpatialRate P)
    h.isOpen h.ordConnected h.zero_mem h.continuousOn_wallVorticityRate

omit h hC₀ in
/-- The temperature rate is `c_l + 2 c_ω`. -/
theorem temperatureRate_eq (σ : ℝ) :
    (wallRescaling P J C₀).temperatureRate σ =
      (wallRescaling P J C₀).spatialRate σ + 2 * (wallRescaling P J C₀).vorticityRate σ :=
  rfl

/-- The clock is `C¹` on `τ(J)`. -/
theorem contDiffOn_physicalTime :
    ContDiffOn ℝ 1 (wallRescaling P J C₀).physicalTime (wallRescaledTimes P J) :=
  contDiffOn_one_of_hasDerivAt h.isOpen_wallRescaledTimes
    (fun _ hσ ↦ (h.satisfiesDynamicRescalingLawsAt hC₀ hσ).physicalTime_hasDerivAt)
    (h.continuousOn_vorticityScale hC₀)

/-- The vorticity scale is `C¹` on `τ(J)`. -/
theorem contDiffOn_vorticityScale :
    ContDiffOn ℝ 1 (wallRescaling P J C₀).vorticityScale (wallRescaledTimes P J) :=
  contDiffOn_one_of_hasDerivAt h.isOpen_wallRescaledTimes
    (fun _ hσ ↦ (h.satisfiesDynamicRescalingLawsAt hC₀ hσ).vorticityScale_hasDerivAt)
    ((h.continuousOn_vorticityRate (C₀ := C₀)).mul (h.continuousOn_vorticityScale hC₀))

/-- The spatial scale is `C¹` on `τ(J)`. -/
theorem contDiffOn_spatialScale :
    ContDiffOn ℝ 1 (wallRescaling P J C₀).spatialScale (wallRescaledTimes P J) :=
  contDiffOn_one_of_hasDerivAt h.isOpen_wallRescaledTimes
    (fun _ hσ ↦ (h.satisfiesDynamicRescalingLawsAt hC₀ hσ).spatialScale_hasDerivAt)
    ((h.continuousOn_spatialRate (C₀ := C₀)).neg.mul (h.continuousOn_spatialScale hC₀))

/-- The temperature scale is `C¹` on `τ(J)`. -/
theorem contDiffOn_temperatureScale :
    ContDiffOn ℝ 1 (wallRescaling P J C₀).temperatureScale (wallRescaledTimes P J) :=
  contDiffOn_one_of_hasDerivAt h.isOpen_wallRescaledTimes
    (fun _ hσ ↦ (h.satisfiesDynamicRescalingLawsAt hC₀ hσ).temperatureScale_hasDerivAt)
    (((h.continuousOn_spatialRate (C₀ := C₀)).add
      (continuousOn_const.mul (h.continuousOn_vorticityRate (C₀ := C₀)))).mul
      (h.continuousOn_temperatureScale hC₀))

/-- A dynamic pullback of a field jointly `C¹` on `ℝ² × [0, T)` is jointly `C¹` on the
nonnegative rescaled times. -/
theorem contDiffOn_dynamicPullback {f : ℝ^2 → ℝ → ℝ} {A : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 (fun p : ℝ^2 × ℝ ↦ f p.1 p.2) (univ ×ˢ lifeSpan T))
    (hA : ContDiffOn ℝ 1 A (wallRescaledTimes P J)) :
    ContDiffOn ℝ 1 (fun p : ℝ^2 × ℝ ↦ dynamicPullback f A (wallRescaling P J C₀).spatialScale
      (wallRescaling P J C₀).physicalTime p.1 p.2)
      (univ ×ˢ (wallRescaledTimes P J ∩ Ici 0)) := by
  set D := wallRescaling P J C₀
  set S := wallRescaledTimes P J ∩ Ici 0
  have hsnd : ContDiffOn ℝ 1 (fun p : ℝ^2 × ℝ ↦ p.2) (univ ×ˢ S) := contDiff_snd.contDiffOn
  have hmaps : MapsTo (fun p : ℝ^2 × ℝ ↦ p.2) (univ ×ˢ S) (wallRescaledTimes P J) :=
    fun p hp ↦ hp.2.1
  have hg : ContDiffOn ℝ 1 (fun p : ℝ^2 × ℝ ↦ (D.spatialScale p.2 • p.1, D.physicalTime p.2))
      (univ ×ˢ S) :=
    (((h.contDiffOn_spatialScale hC₀).comp hsnd hmaps).smul contDiff_fst.contDiffOn).prodMk
      ((h.contDiffOn_physicalTime hC₀).comp hsnd hmaps)
  have hgmaps : MapsTo (fun p : ℝ^2 × ℝ ↦ (D.spatialScale p.2 • p.1, D.physicalTime p.2))
      (univ ×ˢ S) (univ ×ˢ lifeSpan T) := fun p hp ↦
    ⟨mem_univ _, h.physicalTime_mem_lifeSpan (C₀ := C₀) hp.2.1 hp.2.2⟩
  exact (hA.comp hsnd hmaps).smul (hf.comp hg hgmaps)

end IsWallNormalizationSetting

/-! ### The rescaled system with the normalization -/

namespace IsWallNormalizationSetting

variable {P : VorticityStreamFields} {v : ℝ → ℝ^2 → ℝ^2} {T : ℝ≥0∞} {J : Set ℝ}
  (h : IsWallNormalizationSetting P v T J) {C₀ : ℝ} (hC₀ : 0 < C₀)

/-- The rescaled vorticity: `ω̃(x, σ) = C_ω(σ) ω(C_l(σ) x, t(σ))` with the reflected vorticity. -/
theorem vorticity_wallRescaledSolution (x : ℝ^2) (σ : ℝ) :
    (wallRescaledSolution P J C₀).vorticity x σ = (wallRescaling P J C₀).vorticityScale σ *
      P.reflectTimeZero.vorticity ((wallRescaling P J C₀).spatialScale σ • x)
        ((wallRescaling P J C₀).physicalTime σ) :=
  rfl

/-- The rescaled temperature: `θ̃(x, σ) = C_θ(σ) θ(C_l(σ) x, t(σ))` with the reflected
temperature. -/
theorem temperature_wallRescaledSolution (x : ℝ^2) (σ : ℝ) :
    (wallRescaledSolution P J C₀).temperature x σ = (wallRescaling P J C₀).temperatureScale σ *
      P.reflectTimeZero.temperature ((wallRescaling P J C₀).spatialScale σ • x)
        ((wallRescaling P J C₀).physicalTime σ) :=
  rfl

include h hC₀

/-- **Classical regularity** of the rescaled solution at the nonnegative rescaled times. -/
theorem regularity :
    HasClassicalVorticityStreamRegularityOn (wallRescaledSolution P J C₀)
      (wallRescaledTimes P J ∩ Ici 0) := by
  set D := wallRescaling P J C₀
  have hreg := h.solution.regularity
  have hRω : ContDiffOn ℝ 1 (fun p : ℝ^2 × ℝ ↦ P.reflectTimeZero.vorticity p.1 p.2)
      (univ ×ˢ lifeSpan T) :=
    hreg.vorticity_contDiffOn.congr fun p hp ↦ P.reflectTimeZero_vorticity hp.2.1 p.1
  have hRθ : ContDiffOn ℝ 1 (fun p : ℝ^2 × ℝ ↦ P.reflectTimeZero.temperature p.1 p.2)
      (univ ×ˢ lifeSpan T) :=
    hreg.temperature_contDiffOn.congr fun p hp ↦ P.reflectTimeZero_temperature hp.2.1 p.1
  have hpath {x : ℝ^2} {σ : ℝ} (hσ : σ ∈ wallRescaledTimes P J) :
      HasDerivAt (fun s ↦ (D.spatialScale s • x, D.physicalTime s))
        ((-D.spatialRate σ * D.spatialScale σ) • x, D.vorticityScale σ) σ :=
    ((h.satisfiesDynamicRescalingLawsAt hC₀ hσ).spatialScale_hasDerivAt.smul_const x).prodMk
      (h.satisfiesDynamicRescalingLawsAt hC₀ hσ).physicalTime_hasDerivAt
  refine
    { vorticity_contDiffOn :=
        h.contDiffOn_dynamicPullback hC₀ hRω (h.contDiffOn_vorticityScale hC₀)
      temperature_contDiffOn :=
        h.contDiffOn_dynamicPullback hC₀ hRθ (h.contDiffOn_temperatureScale hC₀)
      vorticity_differentiableAt_time := fun {x σ} hσ ↦ ?_
      temperature_differentiableAt_time := fun {x σ} hσ ↦ ?_
      streamFunction_spatial_contDiff := fun {σ} hσ ↦ ?_ }
  · have ht := h.physicalTime_mem_lifeSpan (C₀ := C₀) hσ.1 hσ.2
    have hd := (h.solution.differentiableAt_reflectTimeZero_vorticity ht
      (D.spatialScale σ • x)).comp σ (hpath (x := x) hσ.1).differentiableAt
    have hA := (h.satisfiesDynamicRescalingLawsAt hC₀ hσ.1).vorticityScale_hasDerivAt
    exact hA.differentiableAt.mul hd
  · have ht := h.physicalTime_mem_lifeSpan (C₀ := C₀) hσ.1 hσ.2
    have hd := (h.solution.differentiableAt_reflectTimeZero_temperature ht
      (D.spatialScale σ • x)).comp σ (hpath (x := x) hσ.1).differentiableAt
    have hA := (h.satisfiesDynamicRescalingLawsAt hC₀ hσ.1).temperatureScale_hasDerivAt
    exact hA.differentiableAt.mul hd
  · have ht := h.physicalTime_mem_lifeSpan (C₀ := C₀) hσ.1 hσ.2
    exact contDiff_const.mul
      ((hreg.streamFunction_spatial_contDiff ht).comp (contDiff_const_smul _))

/-- **The rescaled temperature equation** `θ_t + (c_l x + u)·∇θ = c_θ θ` on the central cell at
the nonnegative rescaled times. -/
theorem temperature_equation {σ : ℝ} (hσ : σ ∈ wallRescaledTimes P J ∩ Ici 0) {x : ℝ^2}
    (hx : x ∈ rescaledDomain ((wallRescaling P J C₀).spatialScale σ)) :
    deriv (fun s ↦ (wallRescaledSolution P J C₀).temperature x s) σ +
        advectiveDerivative (fun y ↦ (wallRescaling P J C₀).spatialRate σ • y +
          rescaledVelocity ((wallRescaling P J C₀).spatialScale σ)
            (fun q ↦ (wallRescaledSolution P J C₀).streamFunction q σ) y)
          (fun y ↦ (wallRescaledSolution P J C₀).temperature y σ) x =
      (wallRescaling P J C₀).temperatureRate σ * (wallRescaledSolution P J C₀).temperature x σ := by
  set D := wallRescaling P J C₀
  have hlaws := h.satisfiesDynamicRescalingLawsAt hC₀ hσ.1
  have ht := h.physicalTime_mem_lifeSpan (C₀ := C₀) hσ.1 hσ.2
  have hy : D.spatialScale σ • x ∈ rescaledDomain 1 :=
    (mem_rescaledDomain_mul_iff one_pos hlaws.spatialScale_pos (one_mul _)).1 hx
  have hres := temperatureResidual_dynamicallyRescaledFields D P.reflectTimeZero x σ
    hlaws.toSatisfiesDynamicScaleODEsAt hlaws.spatialScale_pos.ne'
    (h.solution.differentiableAt_reflectTimeZero_temperature ht _)
    ((h.solution.regularity.streamFunction_spatial_contDiff ht).differentiable (by norm_num) _)
  rw [show dynamicSimilarityPoint D x σ = D.spatialScale σ • x from rfl,
    h.solution.temperatureResidual_reflectTimeZero ht hy, mul_zero] at hres
  unfold temperatureResidual transportVelocity at hres
  rw [rescaledVelocity_eq_velocity]
  change deriv (fun s ↦ (dynamicallyRescaledFields D P.reflectTimeZero).temperature x s) σ +
      advectiveDerivative (fun y ↦ D.spatialRate σ • y +
        velocity (dynamicallyRescaledFields D P.reflectTimeZero) (D.spatialScale σ) y σ)
        (fun y ↦ (dynamicallyRescaledFields D P.reflectTimeZero).temperature y σ) x =
    D.temperatureRate σ * (dynamicallyRescaledFields D P.reflectTimeZero).temperature x σ
  exact sub_eq_zero.mp hres

/-- **The rescaled vorticity equation** `ω_t + (c_l x + u)·∇ω = c_ω ω + θ_x / r⁴` on the central
cell at the nonnegative rescaled times. -/
theorem vorticity_equation {σ : ℝ} (hσ : σ ∈ wallRescaledTimes P J ∩ Ici 0) {x : ℝ^2}
    (hx : x ∈ rescaledDomain ((wallRescaling P J C₀).spatialScale σ)) :
    deriv (fun s ↦ (wallRescaledSolution P J C₀).vorticity x s) σ +
        advectiveDerivative (fun y ↦ (wallRescaling P J C₀).spatialRate σ • y +
          rescaledVelocity ((wallRescaling P J C₀).spatialScale σ)
            (fun q ↦ (wallRescaledSolution P J C₀).streamFunction q σ) y)
          (fun y ↦ (wallRescaledSolution P J C₀).vorticity y σ) x =
      (wallRescaling P J C₀).vorticityRate σ * (wallRescaledSolution P J C₀).vorticity x σ +
        (∂[(0 : Fin 2)] (fun y ↦ (wallRescaledSolution P J C₀).temperature y σ)) x /
          radius ((wallRescaling P J C₀).spatialScale σ) x ^ 4 := by
  set D := wallRescaling P J C₀
  have hlaws := h.satisfiesDynamicRescalingLawsAt hC₀ hσ.1
  have ht := h.physicalTime_mem_lifeSpan (C₀ := C₀) hσ.1 hσ.2
  have hy : D.spatialScale σ • x ∈ rescaledDomain 1 :=
    (mem_rescaledDomain_mul_iff one_pos hlaws.spatialScale_pos (one_mul _)).1 hx
  have hθd : DifferentiableAt ℝ (fun y ↦ P.reflectTimeZero.temperature y (D.physicalTime σ))
      (dynamicSimilarityPoint D x σ) := by
    have hs : DifferentiableAt ℝ (fun y : ℝ^2 ↦ (y, D.physicalTime σ))
        (dynamicSimilarityPoint D x σ) := by fun_prop
    exact (h.solution.differentiableAt_reflectTimeZero_temperature ht
      (dynamicSimilarityPoint D x σ)).comp (dynamicSimilarityPoint D x σ) hs
  have hres := vorticityResidual_dynamicallyRescaledFields D P.reflectTimeZero x σ
    hlaws.toSatisfiesDynamicScaleODEsAt hlaws.spatialScale_pos.ne' hlaws.sourceScale_eq
    (h.solution.differentiableAt_reflectTimeZero_vorticity ht _) hθd
    ((h.solution.regularity.streamFunction_spatial_contDiff ht).differentiable (by norm_num) _)
  rw [show dynamicSimilarityPoint D x σ = D.spatialScale σ • x from rfl,
    h.solution.vorticityResidual_reflectTimeZero ht hy, mul_zero] at hres
  unfold vorticityResidual transportVelocity at hres
  rw [rescaledVelocity_eq_velocity]
  change deriv (fun s ↦ (dynamicallyRescaledFields D P.reflectTimeZero).vorticity x s) σ +
      advectiveDerivative (fun y ↦ D.spatialRate σ • y +
        velocity (dynamicallyRescaledFields D P.reflectTimeZero) (D.spatialScale σ) y σ)
        (fun y ↦ (dynamicallyRescaledFields D P.reflectTimeZero).vorticity y σ) x =
    D.vorticityRate σ * (dynamicallyRescaledFields D P.reflectTimeZero).vorticity x σ +
      (∂[(0 : Fin 2)] (fun y ↦ (dynamicallyRescaledFields D P.reflectTimeZero).temperature y σ))
        x / radius (D.spatialScale σ) x ^ 4
  exact sub_eq_zero.mp hres

/-- **The rescaled stream function** is the stream function of the cell at the scale `C_l(σ)`,
at the nonnegative rescaled times. -/
theorem stream {σ : ℝ} (hσ : σ ∈ wallRescaledTimes P J ∩ Ici 0) :
    IsRescaledStream ((wallRescaling P J C₀).spatialScale σ)
      (fun x ↦ (wallRescaledSolution P J C₀).vorticity x σ)
      (fun x ↦ (wallRescaledSolution P J C₀).streamFunction x σ) := by
  set D := wallRescaling P J C₀
  have hlaws := h.satisfiesDynamicRescalingLawsAt hC₀ hσ.1
  have ht := h.physicalTime_mem_lifeSpan (C₀ := C₀) hσ.1 hσ.2
  have hS := (h.solution.stream _ ht).const_mul_comp_smul (D.vorticityScale σ) one_pos
    hlaws.spatialScale_pos (one_mul _)
  have hω : (fun x ↦ (wallRescaledSolution P J C₀).vorticity x σ) =
      fun x ↦ D.vorticityScale σ * P.vorticity (D.spatialScale σ • x) (D.physicalTime σ) := by
    funext x
    rw [vorticity_wallRescaledSolution, P.reflectTimeZero_vorticity ht.1]
  rw [hω]
  exact hS

/-- **Support**: the rescaled fields vanish outside the half-disk `|x| < 1/(2 C_l)`. -/
theorem eq_zero_of_le_norm {σ : ℝ} (hσ : σ ∈ wallRescaledTimes P J ∩ Ici 0) {x : ℝ^2}
    (hx : 0 ≤ x 1)
    (hxr : 1 / (2 * (wallRescaling P J C₀).spatialScale σ) ≤ ‖x‖) :
    (wallRescaledSolution P J C₀).vorticity x σ = 0 ∧
      (wallRescaledSolution P J C₀).temperature x σ = 0 := by
  set D := wallRescaling P J C₀
  have hL := (h.satisfiesDynamicRescalingLawsAt hC₀ hσ.1).spatialScale_pos
  have ht := h.physicalTime_mem_lifeSpan (C₀ := C₀) hσ.1 hσ.2
  have hy : 0 ≤ (D.spatialScale σ • x) 1 := by
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact mul_nonneg hL.le hx
  have hn : 1 / 2 ≤ ‖D.spatialScale σ • x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hL]
    rw [div_le_iff₀ (by positivity)] at hxr
    nlinarith
  obtain ⟨hθ, hω⟩ := h.support _ ht _ hy hn
  rw [vorticity_wallRescaledSolution, temperature_wallRescaledSolution,
    P.reflectTimeZero_vorticity ht.1, P.reflectTimeZero_temperature ht.1, hω, hθ]
  simp

omit h hC₀ in
/-- The physical traces at the clock time agree with those of the reflected fields. -/
private theorem traces_reflectTimeZero {t : ℝ} (ht : 0 ≤ t) :
    vorticityXAtOrigin P.reflectTimeZero t = vorticityXAtOrigin P t ∧
      temperatureXXAtOrigin P.reflectTimeZero t = temperatureXXAtOrigin P t := by
  refine ⟨?_, ?_⟩
  · change (∂[(0 : Fin 2)] (fun y ↦ P.reflectTimeZero.vorticity y t)) 0 = _
    rw [reflectTimeZero_vorticity_slice ht]
    rfl
  · change (∂[(0 : Fin 2)] (fun x ↦ (∂[(0 : Fin 2)]
      (fun y ↦ P.reflectTimeZero.temperature y t)) x)) 0 = _
    rw [reflectTimeZero_temperature_slice ht]
    rfl

/-- **The traces of the rescaled solution**: `ω̃_x(0) = C_ω C_l ω_x(0)`,
`θ̃_xx(0) = C_θ C_l² θ_xx(0)` and `ũ_x(0) = C_ω u_x(0)` at the physical time, for the nonnegative
rescaled times. -/
theorem traces_wallRescaledSolution {σ : ℝ} (hσ : σ ∈ wallRescaledTimes P J ∩ Ici 0) :
    (∂[(0 : Fin 2)] (fun x ↦ (wallRescaledSolution P J C₀).vorticity x σ)) 0 =
        (wallRescaling P J C₀).vorticityScale σ * (wallRescaling P J C₀).spatialScale σ *
          vorticityXAtOrigin P ((wallRescaling P J C₀).physicalTime σ) ∧
      xxDerivAtOrigin (fun x ↦ (wallRescaledSolution P J C₀).temperature x σ) =
        (wallRescaling P J C₀).temperatureScale σ * (wallRescaling P J C₀).spatialScale σ *
          (wallRescaling P J C₀).spatialScale σ *
          temperatureXXAtOrigin P ((wallRescaling P J C₀).physicalTime σ) ∧
      (∂[(0 : Fin 2)] (fun x ↦ rescaledVelocity ((wallRescaling P J C₀).spatialScale σ)
          (fun q ↦ (wallRescaledSolution P J C₀).streamFunction q σ) x 0)) 0 =
        (wallRescaling P J C₀).vorticityScale σ *
          wallStrain P ((wallRescaling P J C₀).physicalTime σ) := by
  set D := wallRescaling P J C₀
  set t := D.physicalTime σ
  have hlaws := h.satisfiesDynamicRescalingLawsAt hC₀ hσ.1
  have ht := h.physicalTime_mem_lifeSpan (C₀ := C₀) hσ.1 hσ.2
  have hω1 : ContDiff ℝ 1 (fun y ↦ P.reflectTimeZero.vorticity y t) := by
    rw [reflectTimeZero_vorticity_slice ht.1]
    exact (h.vorticity_smooth.contDiff ht).of_le (by norm_num)
  have hθ3 : ContDiff ℝ 3 (fun y ↦ P.reflectTimeZero.temperature y t) := by
    rw [reflectTimeZero_temperature_slice ht.1]
    exact h.temperature_smooth.contDiff ht
  obtain ⟨htw, hth⟩ := traces_reflectTimeZero (P := P) ht.1
  refine ⟨?_, ?_, ?_⟩
  · have := vorticityXAtOrigin_dynamicallyRescaledFields D P.reflectTimeZero σ
      ((hω1.differentiable (by norm_num)) 0)
    rw [htw] at this
    exact this
  · have h2 := temperatureXXAtOrigin_dynamicallyRescaledFields D P.reflectTimeZero σ
      (hθ3.of_le (by norm_num))
    rw [hth] at h2
    have hθs : ContDiff ℝ 3 (fun x ↦ (wallRescaledSolution P J C₀).temperature x σ) :=
      contDiff_const.mul (hθ3.comp (contDiff_const_smul _))
    have hc : ContinuousAt (∂[(0 : Fin 2)] (∂[(0 : Fin 2)]
        (fun x ↦ (wallRescaledSolution P J C₀).temperature x σ))) 0 :=
      (Boussinesq.BoundaryBlowup.contDiff_partialDeriv (n := 1)
        (Boussinesq.BoundaryBlowup.contDiff_partialDeriv (n := 2) hθs 0) 0).continuous.continuousAt
    rw [xxDerivAtOrigin, Boussinesq.BoundaryBlowup.originLimit_eq hc]
    exact h2
  · have hφ := h.solution.regularity.streamFunction_spatial_contDiff ht
    have hfun : (fun q ↦ (wallRescaledSolution P J C₀).streamFunction q σ) =
        fun y ↦ D.vorticityScale σ / D.spatialScale σ ^ 2 *
          P.streamFunction (D.spatialScale σ • y) t :=
      rfl
    rw [hfun, partialDeriv_rescaledVelocity_const_mul_comp_smul (hφ.differentiable (by norm_num))
      _ hlaws.spatialScale_pos.ne'
      ((h.solution.stream t ht).differentiableAt_rescaledVelocity_zero (by simp [radius]))]
    rfl

/-- **The normalization (6.69)** of the rescaled solution at the nonnegative rescaled times. -/
theorem normalization {σ : ℝ} (hσ : σ ∈ wallRescaledTimes P J ∩ Ici 0) :
    (∂[(0 : Fin 2)] (fun x ↦ (wallRescaledSolution P J C₀).vorticity x σ)) 0 ≠ 0 ∧
      (wallRescaling P J C₀).spatialRate σ =
        2 * xxDerivAtOrigin (fun x ↦ (wallRescaledSolution P J C₀).temperature x σ) /
          (∂[(0 : Fin 2)] (fun x ↦ (wallRescaledSolution P J C₀).vorticity x σ)) 0 ∧
      (wallRescaling P J C₀).vorticityRate σ = (wallRescaling P J C₀).spatialRate σ / 2 +
        (∂[(0 : Fin 2)] (fun x ↦ rescaledVelocity ((wallRescaling P J C₀).spatialScale σ)
          (fun q ↦ (wallRescaledSolution P J C₀).streamFunction q σ) x 0)) 0 ∧
      (wallRescaling P J C₀).temperatureRate σ =
        (wallRescaling P J C₀).spatialRate σ + 2 * (wallRescaling P J C₀).vorticityRate σ := by
  obtain ⟨h1, h2, h3⟩ := h.traces_wallRescaledSolution hC₀ hσ
  set D := wallRescaling P J C₀
  set t := D.physicalTime σ
  have ht0 : 0 ≤ t := h.physicalTime_nonneg hσ.1 hσ.2
  have hmax : max t 0 = t := max_eq_left ht0
  have hw : vorticityXAtOrigin P t ≠ 0 := by
    have := h.trace_ne_zero t (physicalTime_mem hσ.1)
    rwa [hmax] at this
  set C := DynamicRescalingData.physicalVorticityScale (wallVorticityRate P) t
  set Λ := DynamicRescalingData.physicalSpatialScale (wallSpatialRate P) t
  have hC : C ≠ 0 := (DynamicRescalingData.physicalVorticityScale_pos _ _).ne'
  have hΛ : Λ ≠ 0 := (DynamicRescalingData.physicalSpatialScale_pos _ _).ne'
  have hC₀' : C₀ ≠ 0 := hC₀.ne'
  have eω : D.vorticityScale σ = C := rfl
  have eL : D.spatialScale σ = C₀ * Λ := rfl
  have eθ : D.temperatureScale σ = C ^ 2 / Λ / C₀ := rfl
  have ecl : D.spatialRate σ = C * wallSpatialRate P t := rfl
  have ecw : D.vorticityRate σ = C * wallVorticityRate P t := rfl
  refine ⟨?_, ?_, ?_, rfl⟩
  · rw [h1, eω, eL]
    exact mul_ne_zero (mul_ne_zero hC (mul_ne_zero hC₀' hΛ)) hw
  · rw [h1, h2, eω, eL, eθ, ecl, wallSpatialRate, hmax]
    field_simp
  · rw [h3, eω, ecw, ecl, wallVorticityRate, wallSpatialRate, hmax]
    field_simp

/-- **The normalized rescaled solution** solves the rescaled system (6.13), with the term
`c_ω ω`, on the central cell, with the scale law, the support control and the normalization
(6.69), at the nonnegative rescaled times of `τ(J)`. This is the class of solutions of Part I,
Theorem 5. Proof: the residuals of the rescaled fields are the scaled residuals of the physical
system, which vanish; the stream function is the dilated stream function of the cell; the
normalization holds because the rates are the physical rates times `C_ω` and the traces scale
by `C_ω C_l`, `C_θ C_l²` and `C_ω`. -/
theorem isRescaledSolutionOn :
    IsRescaledSolutionOn (wallRescaledSolution P J C₀) (wallRescaling P J C₀).spatialScale
      (wallRescaling P J C₀).spatialRate (wallRescaling P J C₀).vorticityRate
      (wallRescaling P J C₀).temperatureRate (wallRescaledTimes P J ∩ Ici 0) where
  regularity := h.regularity hC₀
  scale_pos _ hσ := (h.satisfiesDynamicRescalingLawsAt hC₀ hσ.1).spatialScale_pos
  scale_hasDerivAt _ hσ := (h.satisfiesDynamicRescalingLawsAt hC₀ hσ.1).spatialScale_hasDerivAt
  support _ hσ _ hx hxr := h.eq_zero_of_le_norm hC₀ hσ hx hxr
  temperature_equation _ hσ _ hx := h.temperature_equation hC₀ hσ hx
  vorticity_equation _ hσ _ hx := h.vorticity_equation hC₀ hσ hx
  stream _ hσ := h.stream hC₀ hσ
  normalization _ hσ := h.normalization hC₀ hσ

omit hC₀ in
/-- **The initial data** of the rescaled solution: `ω̃(x, 0) = ω(C₀ x, 0)` and
`θ̃(x, 0) = θ(C₀ x, 0) / C₀`. -/
theorem initialData (x : ℝ^2) :
    (wallRescaledSolution P J C₀).vorticity x 0 = P.vorticity (C₀ • x) 0 ∧
      (wallRescaledSolution P J C₀).temperature x 0 = P.temperature (C₀ • x) 0 / C₀ := by
  rw [vorticity_wallRescaledSolution, temperature_wallRescaledSolution, h.vorticityScale_zero,
    h.spatialScale_zero, h.temperatureScale_zero, h.physicalTime_zero,
    P.reflectTimeZero_vorticity le_rfl, P.reflectTimeZero_temperature le_rfl]
  constructor
  · ring
  · ring

end IsWallNormalizationSetting

end Euler.BoundaryBlowup
