/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Normalization.Existence
public import EulerBlowup.Boundary.Support
import EulerBlowup.Boundary.SupportTransport
import EulerBlowup.Boundary.Normalization.Uniqueness

/-!
# The global solution near the truncated profile

## Motivation

What does the closing of the Euler bootstrap deliver, in one statement that both the stability
theorem and the blowup theorem can read? (step 5 of the Euler outline, the interface between the
closing and the two theorems; questions `bb-steps` and `bb-euler`)

## The idea

`IsGlobalWallSolution` collects what the closing of the bootstrap (Part I, Section 6.5) gives for
the normalized rescaling of a solution `Q` of the physical system near the wall
(`IsWallNormalizationSetting`) from rescaled data `(ω₀, θ₀)` at the initial scale `C₀`: the
rescaled times are all of `[0, ∞)`; the dilation rate is `c̄_l`; the total vorticity rate stays
within `100 E_*` of the rate `c̄_ω,2D` of the two-dimensional profile and of the rate
`c̄_ω = c̄_l/2 + ū_x(0)` of the truncated profile at the scale `C₀`; the rescaled vorticity and
temperature gradient stay within `200 E_*` of the truncated profile on the rescaled domain; and
the supports obey Assumption 1, `C_l (1 + S) < 4⁻⁶`. The stability theorem and the physical
blowup are read off from it. At every nonnegative rescaled time the fields satisfy the bounds of
Theorem 5 (`StaysNearTruncatedProfile`): the bound of the strain about `ū_x(0)` and the bound of
the rate about `c̄_ω` are one, since `c_ω = c_l/2 + u_x(0)` by the normalization (6.69) and
`c_l = c̄_l`; the version of 9 December 2026 prints the first and centres the rate at `c̄_ω,2D`,
which Lean bounds as well.

## Main results

* `IsGlobalWallSolution P χ ν C₀ ω₀ θ₀ Q v Tp J` (a structure of eleven statements, a definition):
  the global solution of the closing, for a profile `P`, a truncation `(χ, ν)`, rescaled data
  and the normalized rescaling of the physical solution `Q` with particle field `v`, life span
  `Tp` and physical times `J`.
* `IsGlobalWallSolution.staysNearTruncatedProfile`: the bounds of Theorem 5 at every
  nonnegative rescaled time.
* `IsGlobalWallSolution.hasWallControlOn` and `IsGlobalWallSolution.isUniqueWallRescaledSolution`:
  the rescaled solution has the control of the class of Theorem 5 on `[0, ∞)` and is the only
  solution of that class from its data at its initial scale.

## Relations

The setting `IsWallNormalizationSetting`, the rescaling `wallRescaling` and the rescaled
solution `wallRescaledSolution` are in `Normalization/Rescaling.lean`; the support size
`supportSize` is in `Support.lean`; the uniqueness of the rescaled solution is
`isUniqueWallRescaledSolution` (`Normalization/Uniqueness.lean`). `exists_isGlobalWallSolution` and
`exists_closing_of_certificates` (`Closing.lean`) produce the structure;
`exists_stabilityAt_of_certificates` reads the stability of Theorem 5 off it, and
`Blowup/Physical.lean` and `Blowup/FiniteTime.lean` derive the finite-time blowup from it
(`blowsUpInCylinder_of_isGlobalWallSolution`). `StaysNearTruncatedProfile` is in
`Interfaces/Statements.lean`.

## What stays open

Nothing in this module.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Boussinesq Boussinesq.BoundaryBlowup
open Boussinesq.HalfPlane (lifeSpan)
open scoped ENNReal NNReal

set_option linter.missingDocs true

/-- **The global solution of the closing** for the profile `P`, the truncation `(χ, ν)`, rescaled
data `(ω₀, θ₀)` at the initial scale `C₀` and the normalized rescaling of the physical solution
`Q` with particle field `v`, life span `Tp` and physical times `J`. -/
structure IsGlobalWallSolution (P : FrozenProfile) (χ : ℝ → ℝ) (ν C₀ : ℝ) (ω₀ θ₀ : ℝ^2 → ℝ)
    (Q : VorticityStreamFields) (v : ℝ → ℝ^2 → ℝ^2) (Tp : ℝ≥0∞) (J : Set ℝ) : Prop where
  /-- The setting of the normalized rescaling. -/
  setting : IsWallNormalizationSetting Q v Tp J
  /-- The initial scale is positive. -/
  scale_pos : 0 < C₀
  /-- The rescaled data. -/
  initial : HasInitialData (wallRescaledSolution Q J C₀) ω₀ θ₀
  /-- Every nonnegative time is a rescaled time. -/
  global : ∀ σ, 0 ≤ σ → σ ∈ wallRescaledTimes Q J
  /-- The dilation rate is `c̄_l`. -/
  spatialRate : ∀ σ, 0 ≤ σ → (wallRescaling Q J C₀).spatialRate σ = P.spatialRate
  /-- The vorticity rate stays within `100 E_*` of the rate `c̄_ω,2D` of the planar profile. -/
  vorticityRate : ∀ σ, 0 ≤ σ →
    |(wallRescaling Q J C₀).vorticityRate σ - P.vorticityRate| < 100 * (energyThreshold : ℝ)
  /-- The vorticity rate stays within `100 E_*` of the rate `c̄_ω = c̄_l/2 + ū_x(0)` of the
  truncated profile at the initial scale, for every rescaled stream `Ψ̄` of `ω̄₀` at `C₀`. -/
  profileRate : ∀ σ, 0 ≤ σ → ∀ Ψ : ℝ^2 → ℝ, IsRescaledStream C₀ (truncatedProfile P χ ν).1 Ψ →
    |(wallRescaling Q J C₀).vorticityRate σ - (P.spatialRate / 2 + rescaledStrain C₀ Ψ)| <
      100 * (energyThreshold : ℝ)
  /-- The vorticity stays within `200 E_*` of the truncated profile. -/
  vorticity : ∀ σ, 0 ≤ σ →
    supNormOn (rescaledDomain ((wallRescaling Q J C₀).spatialScale σ))
        (fun x ↦ (wallRescaledSolution Q J C₀).vorticity x σ - (truncatedProfile P χ ν).1 x) <
      ENNReal.ofReal (200 * energyThreshold)
  /-- The horizontal temperature gradient stays within `200 E_*` of the truncated profile. -/
  temperature_x : ∀ σ, 0 ≤ σ →
    supNormOn (rescaledDomain ((wallRescaling Q J C₀).spatialScale σ))
        (fun x ↦ (∂[(0 : Fin 2)] (fun y ↦ (wallRescaledSolution Q J C₀).temperature y σ)) x -
          (∂[(0 : Fin 2)] (truncatedProfile P χ ν).2) x) <
      ENNReal.ofReal (200 * energyThreshold)
  /-- The vertical temperature gradient stays within `200 E_*` of the truncated profile. -/
  temperature_y : ∀ σ, 0 ≤ σ →
    supNormOn (rescaledDomain ((wallRescaling Q J C₀).spatialScale σ))
        (fun x ↦ (∂[(1 : Fin 2)] (fun y ↦ (wallRescaledSolution Q J C₀).temperature y σ)) x -
          (∂[(1 : Fin 2)] (truncatedProfile P χ ν).2) x) <
      ENNReal.ofReal (200 * energyThreshold)
  /-- Assumption 1: `C_l (1 + S) < 4⁻⁶`. -/
  support : ∀ σ, 0 ≤ σ → (wallRescaling Q J C₀).spatialScale σ *
    (1 + supportSize (wallRescaledSolution Q J C₀) 2 (wallRescaling Q J C₀).spatialScale σ) <
      1 / 4 ^ 6

namespace IsGlobalWallSolution

variable {P : FrozenProfile} {χ : ℝ → ℝ} {ν C₀ : ℝ} {ω₀ θ₀ : ℝ^2 → ℝ}
  {Q : VorticityStreamFields} {v : ℝ → ℝ^2 → ℝ^2} {Tp : ℝ≥0∞} {J : Set ℝ}

/-- **The bounds of Theorem 5 at every nonnegative rescaled time** for the global solution of the
closing. The bound `|u_x(t, 0) - ū_x(0)| < 100 E_*` is the field `profileRate`, since
`c_ω = c_l/2 + u_x(0)` by the normalization (6.69) and `c_l = c̄_l`. -/
theorem staysNearTruncatedProfile (h : IsGlobalWallSolution P χ ν C₀ ω₀ θ₀ Q v Tp J) {t : ℝ}
    (ht : 0 ≤ t) :
    StaysNearTruncatedProfile P χ ν C₀ (wallRescaledSolution Q J C₀)
      (wallRescaling Q J C₀).spatialScale (wallRescaling Q J C₀).spatialRate
      (wallRescaling Q J C₀).vorticityRate t := by
  have hsol := (h.setting.isRescaledSolutionOn h.scale_pos).mono
    fun σ (hσ : σ ∈ Ici (0 : ℝ)) ↦ ⟨h.global σ hσ, hσ⟩
  refine ⟨h.spatialRate t ht, h.vorticity t ht, h.temperature_x t ht, h.temperature_y t ht,
    h.vorticityRate t ht, fun Ψ hΨ ↦ ?_⟩
  have hp := h.profileRate t ht Ψ hΨ
  have hu : (wallRescaling Q J C₀).vorticityRate t = (wallRescaling Q J C₀).spatialRate t / 2 +
      rescaledStrain ((wallRescaling Q J C₀).spatialScale t)
        (fun q ↦ (wallRescaledSolution Q J C₀).streamFunction q t) :=
    (hsol.normalization t ht).2.2.1
  rw [h.spatialRate t ht] at hu
  refine ⟨?_, by rwa [abs_sub_comm]⟩
  have := abs_lt.mp hp
  rw [abs_lt]
  constructor <;> linarith

/-- **The global solution of the closing has the control of the class of Theorem 5**
(`HasWallControlOn` on `[0, ∞)`): the rates are continuous because every nonnegative time is a
rescaled time of the setting, the temperature slices are `C²` because the physical temperature
is `C³`, and on every `[0, σ₀]` the vorticity and the temperature vanish where `|x| ≥ 4⁻⁶ / C_l`
by Assumption 1,
`C_l (1 + S) < 4⁻⁶`, the field `support`. -/
theorem hasWallControlOn (h : IsGlobalWallSolution P χ ν C₀ ω₀ θ₀ Q v Tp J) :
    HasWallControlOn (wallRescaledSolution Q J C₀) (wallRescaling Q J C₀).spatialScale
      (wallRescaling Q J C₀).spatialRate (wallRescaling Q J C₀).vorticityRate ⊤ := by
  have hsub : lifeSpan ⊤ ⊆ wallRescaledTimes Q J := fun σ hσ ↦ h.global σ hσ.1
  have hsol := (h.setting.isRescaledSolutionOn h.scale_pos).mono
    fun σ (hσ : σ ∈ Ici (0 : ℝ)) ↦ ⟨h.global σ hσ, hσ⟩
  refine ⟨(h.setting.continuousOn_spatialRate (C₀ := C₀)).mono hsub,
    (h.setting.continuousOn_vorticityRate (C₀ := C₀)).mono hsub, fun σ hσ ↦ ?_,
    fun σ₀ _ ↦ ⟨1 / 4 ^ 6, by norm_num, fun σ hσ x hx hxr ↦
      (hsol.eq_zero_of_scale_mul_lt hσ.1 (h.support σ hσ.1) hx hxr).symm⟩⟩
  have ht := h.setting.physicalTime_mem_lifeSpan (C₀ := C₀) (h.global σ hσ.1) hσ.1
  have hθ3 : ContDiff ℝ 3 (fun y ↦ Q.reflectTimeZero.temperature y
      ((wallRescaling Q J C₀).physicalTime σ)) := by
    rw [reflectTimeZero_temperature_slice ht.1]
    exact h.setting.temperature_smooth.contDiff ht
  exact (contDiff_const.mul (hθ3.comp (contDiff_const_smul _))).of_le (by norm_num)

/-- **The rescaled solution of the closing is the only one** from `(ω₀, θ₀)` at the initial
scale `C₀` in the class of Theorem 5 (`IsUniqueWallRescaledSolution`). Proof:
`isUniqueWallRescaledSolution` (`Normalization/Uniqueness.lean`) with `hasWallControlOn`. -/
theorem isUniqueWallRescaledSolution (h : IsGlobalWallSolution P χ ν C₀ ω₀ θ₀ Q v Tp J) :
    IsUniqueWallRescaledSolution (wallRescaledSolution Q J C₀)
      (wallRescaling Q J C₀).spatialScale (wallRescaling Q J C₀).spatialRate
      (wallRescaling Q J C₀).vorticityRate (wallRescaling Q J C₀).temperatureRate ω₀ θ₀ :=
  Euler.BoundaryBlowup.isUniqueWallRescaledSolution
    ((h.setting.isRescaledSolutionOn h.scale_pos).mono
      fun σ (hσ : σ ∈ Ici (0 : ℝ)) ↦ ⟨h.global σ hσ, hσ⟩) h.hasWallControlOn h.initial

end IsGlobalWallSolution

end Euler.BoundaryBlowup
