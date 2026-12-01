/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.SupportTransport
import Mathlib.Analysis.Calculus.Deriv.Shift
import PDE.Analysis.ODE.Flow.Horizons

/-!
# Supports over short times

## Motivation

The support control from time `0` has a constant larger than one, so it does not say that the
support changes little in a short time. How far can the support reach at a time `t` if it lies
in the disk of radius `R` at an earlier time `t₀`, with a bound that tends to `R` as `t ↓ t₀`?
(the continuity argument of the bootstrap, step 4 of the Euler outline; question `bb-euler`)

## The idea

The rescaled system (6.13) is invariant under translations in time: the fields
`F(·, t₀ + t)` with the rates `c(t₀ + t)` solve it on `[0, T - t₀)`
(`IsRescaledSolutionOn.shift`), and the hypotheses of the support control translate with them
(`IsSupportControlled.shift`). Applied to the translated solution,
`eq_zero_of_sublinearBound_lt` bounds the support at a time `t ≥ t₀` by the support at `t₀`:
if the fields vanish outside the disk of radius `R` at time `t₀`, they vanish outside the
disk of radius `sublinearBound c_l(t₀ + ·) A δ R (t - t₀) - 1` at time `t`
(`eq_zero_of_shift`). The bound tends to `R` as `t ↓ t₀`, which is what the continuity
argument of the bootstrap needs, while the support control of `SupportControl.lean` starts at
time `0` and keeps a constant that does not.

## Main results

* `shiftFields`: the fields `F(x, t₀ + t)` (definition).
* `IsRescaledSolutionOn.shift`: the translated fields, scale and rates solve the rescaled
  system on `[0, T - t₀)` (**all** solutions on `[0, T)` and `t₀ ≥ 0`).
* `IsSupportControlled.shift`: the hypotheses of the support control hold for the translated
  solution and particle field, with the same constants (**all** `t₀ ≥ 0`).
* `eq_zero_of_shift`: if the fields vanish at time `t₀` on the closed upper half-plane outside
  the disk of radius `R`, they vanish at a time `t ∈ [t₀, T)` at the points with
  `sublinearBound c_l(t₀ + ·) A δ R (t - t₀) < 1 + ‖x‖` (**all** solutions with the hypotheses
  `IsSupportControlled`, `c₀ > 0`, `A ≥ 0`, `δ > 0`).

## Relations

`IsSupportControlled` and `eq_zero_of_sublinearBound_lt` are from `SupportTransport.lean`, and
`IsRescaledSolutionOn` is from `Interfaces/Statements.lean`. The growth bound
`PDE.Analysis.ODE.sublinearBound` and the translation of a Lipschitz field in time
(`PDE.Analysis.ODE.IsLipschitzFieldOn.shift`) are from PDEAtlas.

`eq_zero_of_shift` is used once, in `IsWallNormalizationSetting.exists_scale_mul_lt_of_le_half`
(`Stability/Continuity.lean`): the smallness of `C_l (1 + S)` with half the margin survives a
short time with the whole margin, which is the step of the persistence of the support
assumption of the bootstrap.

## What stays open

The limit of the bound as `t ↓ t₀` is not computed here; `Stability/Continuity.lean` bounds it
for short times. The hypotheses `IsSupportControlled` are not verified here.
-/

@[expose] public section

namespace Euler.BoundaryBlowup

open Set Filter Boussinesq PDE.Analysis.ODE
open scoped Topology NNReal

set_option linter.missingDocs true

noncomputable section

/-- The fields translated in time by `t₀`: `F(x, t₀ + t)`. -/
def shiftFields (F : VorticityStreamFields) (t₀ : ℝ) : VorticityStreamFields where
  vorticity x t := F.vorticity x (t₀ + t)
  temperature x t := F.temperature x (t₀ + t)
  streamFunction x t := F.streamFunction x (t₀ + t)

variable {sol : VorticityStreamFields} {scale cl cω cθ : ℝ → ℝ} {T t₀ : ℝ}

/-- The translation maps `[0, T - t₀)` into `[0, T)` for `t₀ ≥ 0`. -/
theorem add_mem_Ico_sub (ht₀ : 0 ≤ t₀) {t : ℝ} (ht : t ∈ Ico 0 (T - t₀)) : t₀ + t ∈ Ico 0 T :=
  ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- **The rescaled system is invariant under translations in time.** -/
theorem IsRescaledSolutionOn.shift (h : IsRescaledSolutionOn sol scale cl cω cθ (Ico 0 T))
    (ht₀ : 0 ≤ t₀) :
    IsRescaledSolutionOn (shiftFields sol t₀) (fun t ↦ scale (t₀ + t)) (fun t ↦ cl (t₀ + t))
      (fun t ↦ cω (t₀ + t)) (fun t ↦ cθ (t₀ + t)) (Ico 0 (T - t₀)) := by
  have hmap : MapsTo (fun p : ℝ^2 × ℝ ↦ (p.1, t₀ + p.2)) (univ ×ˢ Ico 0 (T - t₀))
      (univ ×ˢ Ico 0 T) := fun p hp ↦ ⟨mem_univ _, add_mem_Ico_sub ht₀ hp.2⟩
  have hshift : ContDiff ℝ 1 (fun p : ℝ^2 × ℝ ↦ (p.1, t₀ + p.2)) :=
    contDiff_fst.prodMk (contDiff_const.add contDiff_snd)
  refine
    { regularity :=
        { vorticity_contDiffOn := h.regularity.vorticity_contDiffOn.comp hshift.contDiffOn hmap
          temperature_contDiffOn :=
            h.regularity.temperature_contDiffOn.comp hshift.contDiffOn hmap
          vorticity_differentiableAt_time := fun {x t} ht ↦ by
            have := h.regularity.vorticity_differentiableAt_time (x := x)
              (add_mem_Ico_sub ht₀ ht)
            exact this.comp t ((differentiableAt_id).const_add t₀)
          temperature_differentiableAt_time := fun {x t} ht ↦ by
            have := h.regularity.temperature_differentiableAt_time (x := x)
              (add_mem_Ico_sub ht₀ ht)
            exact this.comp t ((differentiableAt_id).const_add t₀)
          streamFunction_spatial_contDiff := fun {t} ht ↦
            h.regularity.streamFunction_spatial_contDiff (add_mem_Ico_sub ht₀ ht) }
      scale_pos := fun t ht ↦ h.scale_pos _ (add_mem_Ico_sub ht₀ ht)
      scale_hasDerivAt := fun t ht ↦
        (h.scale_hasDerivAt _ (add_mem_Ico_sub ht₀ ht)).comp_const_add t₀ t
      support := fun t ht ↦ h.support _ (add_mem_Ico_sub ht₀ ht)
      temperature_equation := fun t ht x hx ↦ by
        have := h.temperature_equation _ (add_mem_Ico_sub ht₀ ht) x hx
        change deriv (fun s ↦ sol.temperature x (t₀ + s)) t + _ = _
        rw [deriv_comp_const_add (fun s ↦ sol.temperature x s) t₀ t]
        exact this
      vorticity_equation := fun t ht x hx ↦ by
        have := h.vorticity_equation _ (add_mem_Ico_sub ht₀ ht) x hx
        change deriv (fun s ↦ sol.vorticity x (t₀ + s)) t + _ = _
        rw [deriv_comp_const_add (fun s ↦ sol.vorticity x s) t₀ t]
        exact this
      stream := fun t ht ↦ h.stream _ (add_mem_Ico_sub ht₀ ht)
      normalization := fun t ht ↦ h.normalization _ (add_mem_Ico_sub ht₀ ht) }

/-- **The hypotheses of the support control translate in time.** -/
theorem IsSupportControlled.shift {v : ℝ → ℝ^2 → ℝ^2} {c₀ A δ ρ₁ ρ₂ : ℝ}
    (h : IsSupportControlled sol scale cl cω cθ v T c₀ A δ ρ₁ ρ₂) (ht₀ : 0 ≤ t₀) :
    IsSupportControlled (shiftFields sol t₀) (fun t ↦ scale (t₀ + t)) (fun t ↦ cl (t₀ + t))
      (fun t ↦ cω (t₀ + t)) (fun t ↦ cθ (t₀ + t)) (fun t ↦ v (t₀ + t)) (T - t₀) c₀ A δ ρ₁ ρ₂ where
  continuousOn_cl := h.continuousOn_cl.comp (continuous_const.add continuous_id).continuousOn
    fun t ht ↦ add_mem_Ico_sub ht₀ ht
  le_cl := fun t ht ↦ h.le_cl _ (add_mem_Ico_sub ht₀ ht)
  rates_bounded := fun t₁ ht₁ ↦ by
    obtain ⟨M, hM⟩ := h.rates_bounded _ (add_mem_Ico_sub ht₀ ht₁)
    exact ⟨M, fun t ht ↦ hM _ ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  support := fun t ht ↦ h.support _ (add_mem_Ico_sub ht₀ ht)
  radius_lt := h.radius_lt
  radius_le_one := h.radius_le_one
  lipschitz := fun t₁ ht₁ ↦ by
    obtain ⟨K, hK⟩ := h.lipschitz _ (add_mem_Ico_sub ht₀ ht₁)
    exact ⟨K, hK.shift ht₀⟩
  eq_transportField := fun t ht x hx hxr ↦ h.eq_transportField _ (add_mem_Ico_sub ht₀ ht) x hx hxr
  tangent := fun t ht x hx ↦ h.tangent _ (add_mem_Ico_sub ht₀ ht) x hx
  norm_le := fun t ht x hx ↦ h.norm_le _ (add_mem_Ico_sub ht₀ ht) x hx

/-- **The fields vanish off the region reached from the support at an earlier time.** If at time
`t₀ ≥ 0` the fields vanish on the closed upper half-plane outside the disk of radius `R ≥ 0`,
then at a time `t ∈ [t₀, T)` they vanish at the points `x` of the closed upper half-plane with
`sublinearBound c_l(t₀ + ·) A δ R (t - t₀) < 1 + ‖x‖`. The bound tends to `1 + R` as `t ↓ t₀`,
which the continuity argument of the bootstrap needs. Proof: `eq_zero_of_sublinearBound_lt` for
the solution translated in time by `t₀`. -/
theorem eq_zero_of_shift (hsol : IsRescaledSolutionOn sol scale cl cω cθ (Ico 0 T))
    {c₀ A δ : ℝ} (hc₀ : 0 < c₀) (hA : 0 ≤ A) (hδ : 0 < δ)
    {v : ℝ → ℝ^2 → ℝ^2} {ρ₁ ρ₂ : ℝ} (hctl : IsSupportControlled sol scale cl cω cθ v T c₀ A δ ρ₁ ρ₂)
    (ht₀ : 0 ≤ t₀) {R : ℝ} (hR : 0 ≤ R)
    (hR₀ : ∀ y : ℝ^2, 0 ≤ y 1 → R < ‖y‖ → sol.temperature y t₀ = 0 ∧ sol.vorticity y t₀ = 0)
    {t : ℝ} (ht₀t : t₀ ≤ t) (htT : t < T) {x : ℝ^2} (hx : 0 ≤ x 1)
    (hlt : sublinearBound (fun s ↦ cl (t₀ + s)) A δ R (t - t₀) < 1 + ‖x‖) :
    sol.temperature x t = 0 ∧ sol.vorticity x t = 0 := by
  have h := eq_zero_of_sublinearBound_lt (hsol.shift ht₀) hc₀ hA hδ (hctl.shift ht₀) hR
    (fun y hy hyR ↦ by simpa [shiftFields] using hR₀ y hy hyR)
    (t := t - t₀) ⟨by linarith, by linarith⟩ hx hlt
  simpa [shiftFields] using h

end

end Euler.BoundaryBlowup
