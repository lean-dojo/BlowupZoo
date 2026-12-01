/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Normalization.Rescaling
public import PDE.Analysis.Evolution.ODE.Linear.OffCountable

/-!
# The traces of the normalized rescaled solution are constant

## Motivation

Does the rescaled solution with the normalization (6.69) keep `ω̃_x(0)` and `θ̃_xx(0)` at their
initial values, and with them the dilation rate `c_l`? With the jets of the data matched to
those of the profile this gives `c_l ≡ c̄_l` in Theorem 5, and it keeps `ω̃_x(0)` away from zero,
which the normalization divides by (step 1 of the Euler outline, the normalized dynamic
rescaling equations; question `bb-steps`).

## The idea

Along the normalized rescaling the traces `W = ω̃_x(0) = C_ω C_l w` and
`H = θ̃_xx(0) = C_θ C_l² h` of the rescaled solution are constant. With the physical jet
equations `w' = -s w + h`, `h' = -2 s h` (`hasDerivAt_vorticityXAtOrigin`,
`hasDerivAt_temperatureXXAtOrigin`), `t' = C_ω`, `C_ω' = c_ω C_ω`, `C_l' = -c_l C_l` and
`C_θ' = c_θ C_θ`,

```text
W' = (c_ω - c_l) W + C_ω² C_l (h - s w),     H' = (c_θ - 2 c_l - 2 C_ω s) H,
```

and both vanish for the rates `c_l = 2 C_ω h/w`, `c_ω = C_ω (h/w + s)`, `c_θ = c_l + 2 c_ω` of
the normalization. A continuous function on `[0, σ]` with zero derivative inside is constant.
So the dilation rate `c_l = 2 H/W` is constant as well.

## Main results

* `IsWallNormalizationSetting.traces_eq`: `ω̃_x(0, σ)` and `θ̃_xx(0, σ)` keep their initial
  values at the nonnegative rescaled times, for **all** normalization settings with a physical
  temperature even in `x` and all `C₀ > 0`.
* `IsWallNormalizationSetting.spatialRate_eq`: the dilation rate `c_l` is constant (the same
  scope).
* `IsWallNormalizationSetting.hasDerivAt_vorticityTrace`,
  `IsWallNormalizationSetting.hasDerivAt_temperatureTrace`: the two traces have zero derivative at
  the positive rescaled times (**all** settings; the second for a temperature even in `x`).
* `IsWallNormalizationSetting.continuousOn_vorticityTrace`,
  `IsWallNormalizationSetting.continuousOn_temperatureTrace`,
  `IsWallNormalizationSetting.physicalTime_pos`: continuity of the traces at the nonnegative
  rescaled times, and positivity of the physical time at positive rescaled times (**all** settings).

## Relations

The jet equations are from `OriginJets.lean`. The scale laws, the formulas
`IsWallNormalizationSetting.traces_wallRescaledSolution` for the traces and
`IsWallNormalizationSetting.normalization` are from `Rescaling.lean`.

`Existence.lean` states the constant traces and the constant dilation rate in
`exists_isRescaledSolutionOn`. `Continuation.lean` uses the constant trace of the vorticity to
exclude that `ω_x(0)` vanishes at the end of the interval of the rescaling.

## What stays open

The evenness in `x` of the physical temperature is a hypothesis; it holds for solutions of the
local theory with even data. Nothing else in this module.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup PDE.Analysis
open Boussinesq.HalfPlane (lifeSpan)
open scoped Topology ENNReal

set_option linter.missingDocs true

namespace IsWallNormalizationSetting

variable {P : VorticityStreamFields} {v : ℝ → ℝ^2 → ℝ^2} {T : ℝ≥0∞} {J : Set ℝ}
  (h : IsWallNormalizationSetting P v T J) {C₀ : ℝ} (hC₀ : 0 < C₀)
include h hC₀

omit hC₀ in
/-- At positive rescaled times of `τ(J)` the physical time is positive. -/
theorem physicalTime_pos {σ : ℝ} (hσ : σ ∈ wallRescaledTimes P J) (hσ0 : 0 < σ) :
    0 < (wallRescaling P J C₀).physicalTime σ := by
  have hmono := DynamicRescalingData.strictMonoOn_rescaledClock h.isOpen h.ordConnected h.zero_mem
    h.continuousOn_wallVorticityRate
  rw [← hmono.lt_iff_lt h.zero_mem (physicalTime_mem hσ),
    DynamicRescalingData.rescaledClock_zero]
  exact (DynamicRescalingData.rescaledClock_physicalTime_ofPhysicalRates
      (a := wallSpatialRate P) hσ).symm ▸ hσ0

/-- **The vorticity trace of the rescaled solution has zero derivative** at the positive
rescaled times. -/
theorem hasDerivAt_vorticityTrace {σ : ℝ} (hσ : σ ∈ wallRescaledTimes P J) (hσ0 : 0 < σ) :
    HasDerivAt (fun s ↦ (wallRescaling P J C₀).vorticityScale s *
      (wallRescaling P J C₀).spatialScale s *
        vorticityXAtOrigin P ((wallRescaling P J C₀).physicalTime s)) 0 σ := by
  have hlaws := h.satisfiesDynamicRescalingLawsAt hC₀ hσ
  have ht := h.physicalTime_mem_lifeSpan (C₀ := C₀) hσ hσ0.le
  have ht0 := h.physicalTime_pos (C₀ := C₀) hσ hσ0
  have hw := (hasDerivAt_vorticityXAtOrigin h.solution h.particle h.vorticity_smooth
    h.temperature_smooth ht ht0).comp σ hlaws.physicalTime_hasDerivAt
  have hd := (hlaws.vorticityScale_hasDerivAt.mul hlaws.spatialScale_hasDerivAt).mul hw
  refine hd.congr_deriv ?_
  simp only [Function.comp_apply, Pi.mul_apply]
  set D := wallRescaling P J C₀
  set t := D.physicalTime σ
  have hmax : max t 0 = t := max_eq_left ht0.le
  have hwne : vorticityXAtOrigin P t ≠ 0 := by
    have := h.trace_ne_zero t (physicalTime_mem hσ)
    rwa [hmax] at this
  have ecl : D.spatialRate σ = D.vorticityScale σ * wallSpatialRate P t := rfl
  have ecw : D.vorticityRate σ = D.vorticityScale σ * wallVorticityRate P t := rfl
  rw [ecl, ecw, wallSpatialRate, wallVorticityRate, hmax]
  field_simp
  ring

/-- **The temperature trace of the rescaled solution has zero derivative** at the positive
rescaled times, when the physical temperature is even in `x`. -/
theorem hasDerivAt_temperatureTrace
    (heven : ∀ t ∈ lifeSpan T, IsTangentiallyEven (fun x ↦ P.temperature x t)) {σ : ℝ}
    (hσ : σ ∈ wallRescaledTimes P J) (hσ0 : 0 < σ) :
    HasDerivAt (fun s ↦ (wallRescaling P J C₀).temperatureScale s *
      (wallRescaling P J C₀).spatialScale s * (wallRescaling P J C₀).spatialScale s *
        temperatureXXAtOrigin P ((wallRescaling P J C₀).physicalTime s)) 0 σ := by
  have hlaws := h.satisfiesDynamicRescalingLawsAt hC₀ hσ
  have ht := h.physicalTime_mem_lifeSpan (C₀ := C₀) hσ hσ0.le
  have ht0 := h.physicalTime_pos (C₀ := C₀) hσ hσ0
  have hθ := (hasDerivAt_temperatureXXAtOrigin h.solution h.particle h.temperature_smooth ht ht0
    (heven _ ht)).comp σ hlaws.physicalTime_hasDerivAt
  have hd := ((hlaws.temperatureScale_hasDerivAt.mul hlaws.spatialScale_hasDerivAt).mul
    hlaws.spatialScale_hasDerivAt).mul hθ
  refine hd.congr_deriv ?_
  simp only [Function.comp_apply, Pi.mul_apply]
  set D := wallRescaling P J C₀
  set t := D.physicalTime σ
  have hmax : max t 0 = t := max_eq_left ht0.le
  have hwne : vorticityXAtOrigin P t ≠ 0 := by
    have := h.trace_ne_zero t (physicalTime_mem hσ)
    rwa [hmax] at this
  have ecl : D.spatialRate σ = D.vorticityScale σ * wallSpatialRate P t := rfl
  have ecw : D.vorticityRate σ = D.vorticityScale σ * wallVorticityRate P t := rfl
  rw [temperatureRate_eq, ecl, ecw, wallSpatialRate, wallVorticityRate, hmax]
  field_simp
  ring

/-- The vorticity trace of the rescaled solution is continuous at the nonnegative rescaled
times. -/
theorem continuousOn_vorticityTrace :
    ContinuousOn (fun s ↦ (wallRescaling P J C₀).vorticityScale s *
      (wallRescaling P J C₀).spatialScale s *
        vorticityXAtOrigin P ((wallRescaling P J C₀).physicalTime s))
      (wallRescaledTimes P J ∩ Ici 0) :=
  (((h.continuousOn_vorticityScale hC₀).mono inter_subset_left).mul
    ((h.continuousOn_spatialScale hC₀).mono inter_subset_left)).mul
    (h.continuousOn_vorticityXAtOrigin.comp
      ((h.contDiffOn_physicalTime hC₀).continuousOn.mono inter_subset_left)
      fun _ hs ↦ h.physicalTime_mem_lifeSpan hs.1 hs.2)

/-- The temperature trace of the rescaled solution is continuous at the nonnegative rescaled
times. -/
theorem continuousOn_temperatureTrace :
    ContinuousOn (fun s ↦ (wallRescaling P J C₀).temperatureScale s *
      (wallRescaling P J C₀).spatialScale s * (wallRescaling P J C₀).spatialScale s *
        temperatureXXAtOrigin P ((wallRescaling P J C₀).physicalTime s))
      (wallRescaledTimes P J ∩ Ici 0) :=
  ((((h.continuousOn_temperatureScale hC₀).mono inter_subset_left).mul
    ((h.continuousOn_spatialScale hC₀).mono inter_subset_left)).mul
    ((h.continuousOn_spatialScale hC₀).mono inter_subset_left)).mul
    (h.continuousOn_temperatureXXAtOrigin.comp
      ((h.contDiffOn_physicalTime hC₀).continuousOn.mono inter_subset_left)
      fun _ hs ↦ h.physicalTime_mem_lifeSpan hs.1 hs.2)

/-- **The traces are constant**: `ω̃_x(0, σ)` and `θ̃_xx(0, σ)` keep their initial values at the
nonnegative rescaled times of `τ(J)`, when the physical temperature is even in `x`. It matters
because the normalization divides by `ω̃_x(0)`, and because the constant traces fix the dilation
rate. Proof: the traces are `C_ω C_l ω_x(0)` and `C_θ C_l² θ_xx(0)` at the physical time; they
are continuous on `[0, σ]` and, by the jet equations and the scale laws with the rates of the
normalization, have zero derivative at positive times. -/
theorem traces_eq (heven : ∀ t ∈ lifeSpan T, IsTangentiallyEven (fun x ↦ P.temperature x t))
    {σ : ℝ} (hσ : σ ∈ wallRescaledTimes P J ∩ Ici 0) :
    (∂[(0 : Fin 2)] (fun x ↦ (wallRescaledSolution P J C₀).vorticity x σ)) 0 =
        (∂[(0 : Fin 2)] (fun x ↦ (wallRescaledSolution P J C₀).vorticity x 0)) 0 ∧
      xxDerivAtOrigin (fun x ↦ (wallRescaledSolution P J C₀).temperature x σ) =
        xxDerivAtOrigin (fun x ↦ (wallRescaledSolution P J C₀).temperature x 0) := by
  have hsub : Icc 0 σ ⊆ wallRescaledTimes P J ∩ Ici 0 := fun s hs ↦
    ⟨h.ordConnected_wallRescaledTimes.out h.zero_mem_wallRescaledTimes hσ.1 hs, hs.1⟩
  have h0 : (0 : ℝ) ∈ wallRescaledTimes P J ∩ Ici 0 := ⟨h.zero_mem_wallRescaledTimes, le_rfl⟩
  have hint {s : ℝ} (hs : s ∈ Ioo 0 σ) : s ∈ wallRescaledTimes P J :=
    (hsub (Ioo_subset_Icc_self hs)).1
  have hW := Evolution.eqOn_const_of_hasDerivAt_zero ((h.continuousOn_vorticityTrace hC₀).mono hsub)
    fun s hs ↦ h.hasDerivAt_vorticityTrace hC₀ (hint hs) hs.1
  have hH := Evolution.eqOn_const_of_hasDerivAt_zero
    ((h.continuousOn_temperatureTrace hC₀).mono hsub)
    fun s hs ↦ h.hasDerivAt_temperatureTrace hC₀ heven (hint hs) hs.1
  obtain ⟨a1, a2, -⟩ := h.traces_wallRescaledSolution hC₀ hσ
  obtain ⟨b1, b2, -⟩ := h.traces_wallRescaledSolution hC₀ h0
  rw [a1, a2, b1, b2]
  exact ⟨hW σ ⟨hσ.2, le_rfl⟩, hH σ ⟨hσ.2, le_rfl⟩⟩

/-- **The dilation rate is constant** at the nonnegative rescaled times of `τ(J)`. In Theorem 5
this is `c_l ≡ c̄_l`, once the jets of the data match those of the profile. Proof: the
normalization gives `c_l = 2 θ̃_xx(0)/ω̃_x(0)`, and the two traces are constant. -/
theorem spatialRate_eq (heven : ∀ t ∈ lifeSpan T, IsTangentiallyEven (fun x ↦ P.temperature x t))
    {σ : ℝ} (hσ : σ ∈ wallRescaledTimes P J ∩ Ici 0) :
    (wallRescaling P J C₀).spatialRate σ = (wallRescaling P J C₀).spatialRate 0 := by
  have h0 : (0 : ℝ) ∈ wallRescaledTimes P J ∩ Ici 0 := ⟨h.zero_mem_wallRescaledTimes, le_rfl⟩
  rw [(h.normalization hC₀ hσ).2.1, (h.normalization hC₀ h0).2.1, (h.traces_eq hC₀ heven hσ).1,
    (h.traces_eq hC₀ heven hσ).2]

end IsWallNormalizationSetting

end Euler.BoundaryBlowup
