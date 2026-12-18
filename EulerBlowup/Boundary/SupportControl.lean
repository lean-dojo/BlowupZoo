/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.SupportTransport
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Support control for the rescaled Euler system

## Motivation

In the rescaled variables the support of the solution expands, because the particles are
pushed outward by the dilation `c_l x`. Why does the support size `S(t)` times the scale
`C_l(t)` stay bounded by a multiple of the initial scale, so that in physical variables the
support stays near the wall point? (the support control of the bootstrap, step 4 of the Euler
outline; question `bb-euler`)

## The idea

Chen and Hou, Part I, Section 6.5, control the support size `S(t)` of Definition 6.2 along the
bootstrap by the argument of [chen2019finite2, Section 9.3.5] (the second reference below): the
total velocity grows sublinearly, `|u| ≲ |x|^(1-δ)` with `δ = 1/64`, and `c_l > 0`, so

```text
C_l(t) (1 + S(t)) ≤ C(S(0)) C_l(0)   for all t ≥ 0.
```

This module proves it under the hypotheses `IsSupportControlled` (an a priori support radius, a
particle field extending the transport field near the support, and the sublinear growth), with
the explicit constant `C(S) = ((1 + S)^δ + A / c₀)^(1/δ)`. The scale law `C_l' = -c_l C_l`
integrates to `C_l(t) = C_l(0) exp (-∫₀ᵗ c_l)` (`scale_eq_mul_exp`), and the fields vanish where
`1 + |x| > exp (∫₀ᵗ c_l) ((1 + S̊(0))^δ + A / c₀)^(1/δ)` (`eq_zero_of_lt_norm`), so the two
exponentials cancel: the growth of the support by the dilation is the decay of the scale.

## Main results

* `scale_eq_mul_exp`: `C_l(t) = C_l(0) exp (-∫₀ᵗ c_l)` on `[0, T)`, for **all** solutions of the
  rescaled system on `[0, T)` with a continuous rate `c_l`.
* `one_add_supportRadius_le`: `1 + S̊(t) ≤ exp (∫₀ᵗ c_l) ((1 + S̊(0))^δ + A / c₀)^(1/δ)`, for
  **all** solutions with the hypotheses `IsSupportControlled`, `c₀ > 0`, `A ≥ 0` and `δ > 0`.
* `scale_mul_one_add_supportSize_le`: the support control
  `C_l(t) (1 + S(t)) ≤ ((1 + S(0))^δ + A / c₀)^(1/δ) C_l(0)` on `[0, T)`, the same scope.

## Relations

`IsSupportControlled` and `eq_zero_of_lt_norm` are from `SupportTransport.lean`, the support
radius and the support size from `Support.lean`, and `IsRescaledSolutionOn` from
`Interfaces/Statements.lean`.

`IsWallNormalizationSetting.scale_mul_one_add_supportSize_le` (`Normalization/ParticleField.lean`)
is the support control for the normalized rescaling of a solution near the wall: it applies
`scale_mul_one_add_supportSize_le` after `IsWallNormalizationSetting.isSupportControlled` has
verified the hypotheses. `SupportPropagation.lean` has the bound from a later starting time,
which the continuity argument of the bootstrap uses.

## What stays open

The hypotheses `IsSupportControlled` are not verified here: the lower bound `c_l ≥ c₀ > 0` of
the rate and the sublinear growth of the velocity with the constant `A` come from the bootstrap.
The value `δ = 1/64` of Part I is not used: the theorems hold for every `δ > 0`.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Definition 6.2 and Section 6.5.
* J. Chen and T. Y. Hou, *Finite time blowup of 2D Boussinesq and 3D Euler equations with
  C^{1,α} velocity and boundary*, Comm. Math. Phys. 383 (2021), Section 9.3.5.
-/

@[expose] public section

namespace Euler.BoundaryBlowup

open Set Filter Boussinesq PDE.Analysis.ODE
open scoped Topology NNReal

set_option linter.missingDocs true

noncomputable section

variable {sol : VorticityStreamFields} {scale cl cω cθ : ℝ → ℝ} {T : ℝ}

private theorem hasDerivWithinAt_integral {c : ℝ → ℝ} {b s : ℝ} (hc : ContinuousOn c (Icc 0 b))
    (hs : s ∈ Ico 0 b) :
    HasDerivWithinAt (fun u ↦ ∫ r in (0)..u, c r) (c s) (Ici s) s := by
  have hb : 0 ≤ b := hs.1.trans hs.2.le
  set c' : ℝ → ℝ := fun u ↦ c (projIcc 0 b hb u)
  have hc' : Continuous c' :=
    hc.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
      (fun u ↦ (projIcc 0 b hb u).property)
  have heq : ∀ u ∈ Icc 0 b, c' u = c u := fun u hu ↦ by simp only [c', projIcc_of_mem hb hu]
  have h := (hc'.integral_hasStrictDerivAt 0 s).hasDerivAt.hasDerivWithinAt (s := Ici s)
  rw [heq s (Ico_subset_Icc_self hs)] at h
  refine h.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [Icc_mem_nhdsGE_of_mem ⟨hs.1, hs.2⟩] with u hu
    exact (intervalIntegral.integral_congr fun r hr ↦ heq r <| by
      rw [uIcc_of_le hu.1] at hr
      exact ⟨hr.1, hr.2.trans hu.2⟩).symm
  · exact (intervalIntegral.integral_congr fun r hr ↦ heq r <| by
      rw [uIcc_of_le hs.1] at hr
      exact ⟨hr.1, hr.2.trans hs.2.le⟩).symm

/-- **The scale law integrated**: `C_l(t) = C_l(0) exp (-∫₀ᵗ c_l)` for a continuous rate. -/
theorem scale_eq_mul_exp (hsol : IsRescaledSolutionOn sol scale cl cω cθ (Ico 0 T))
    (hcl : ContinuousOn cl (Ico 0 T)) {t : ℝ} (ht : t ∈ Ico 0 T) :
    scale t = scale 0 * Real.exp (-∫ r in (0)..t, cl r) := by
  have hclt : ContinuousOn cl (Icc 0 t) := hcl.mono (Icc_subset_Ico_right ht.2)
  set F : ℝ → ℝ := fun s ↦ scale s * Real.exp (∫ r in (0)..s, cl r)
  have hsub : ∀ s ∈ Icc 0 t, s ∈ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hF' : ∀ s ∈ Ico 0 t, HasDerivWithinAt F 0 (Ici s) s := by
    intro s hs
    have h1 := (hsol.scale_hasDerivAt s (hsub s (Ico_subset_Icc_self hs))).hasDerivWithinAt
      (s := Ici s)
    have h2 := (hasDerivWithinAt_integral hclt hs).exp
    convert h1.mul h2 using 1
    ring
  have hprim : ContinuousOn (fun s ↦ ∫ r in (0)..s, cl r) (Icc 0 t) := by
    have hint := intervalIntegral.continuousOn_primitive_interval
      (μ := MeasureTheory.volume) (f := cl) (a := 0) (b := t)
      ((hclt.mono fun r hr ↦ by rwa [uIcc_of_le ht.1] at hr).integrableOn_compact
        isCompact_uIcc)
    rwa [uIcc_of_le ht.1] at hint
  have hFc : ContinuousOn F (Icc 0 t) := fun s hs ↦
    ((hsol.scale_hasDerivAt s (hsub s hs)).continuousAt.continuousWithinAt).mul
      (Real.continuous_exp.continuousAt.comp_continuousWithinAt (hprim s hs))
  have hconst := constant_of_has_deriv_right_zero hFc hF' t ⟨ht.1, le_rfl⟩
  simp only [F, intervalIntegral.integral_same, Real.exp_zero, mul_one] at hconst
  rw [← hconst, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- **The support radius**: `1 + S̊(t) ≤ exp (∫₀ᵗ c_l) ((1 + S̊(0))^δ + A / c₀)^(1/δ)`. -/
theorem one_add_supportRadius_le (hsol : IsRescaledSolutionOn sol scale cl cω cθ (Ico 0 T))
    {c₀ A δ : ℝ} (hc₀ : 0 < c₀) (hA : 0 ≤ A) (hδ : 0 < δ)
    {v : ℝ → ℝ^2 → ℝ^2} {ρ₁ ρ₂ : ℝ} (hctl : IsSupportControlled sol scale cl cω cθ v T c₀ A δ ρ₁ ρ₂)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    1 + supportRadius sol 2 (scale t) t ≤ Real.exp (∫ r in (0)..t, cl r) *
      ((1 + supportRadius sol 2 (scale 0) 0) ^ δ + A / c₀) ^ (1 / δ) := by
  set R₀ := supportRadius sol 2 (scale 0) 0
  have hR₀0 : 0 ≤ R₀ := Real.sInf_nonneg fun _ h ↦ h.1
  set B := Real.exp (∫ r in (0)..t, cl r) * ((1 + R₀) ^ δ + A / c₀) ^ (1 / δ) with hBdef
  have hcl0 : ∀ s ∈ Icc 0 t, 0 ≤ cl s := fun s hs ↦
    hc₀.le.trans (hctl.le_cl s ⟨hs.1, hs.2.trans_lt ht.2⟩)
  have hI : 0 ≤ ∫ r in (0)..t, cl r := intervalIntegral.integral_nonneg ht.1 hcl0
  have hE : 1 ≤ Real.exp (∫ r in (0)..t, cl r) := Real.one_le_exp_iff.2 hI
  have hb : 0 ≤ 1 + R₀ := by linarith
  have hΦ : 1 ≤ ((1 + R₀) ^ δ + A / c₀) ^ (1 / δ) := by
    calc (1 : ℝ) ≤ 1 + R₀ := by linarith
      _ = ((1 + R₀) ^ δ) ^ (1 / δ) := by
          rw [← Real.rpow_mul hb, mul_one_div_cancel hδ.ne', Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hb _)
          (by linarith [div_nonneg hA hc₀.le]) (by positivity)
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hE hΦ
  suffices h : supportRadius sol 2 (scale t) t ≤ B - 1 by linarith
  refine le_of_forall_gt_imp_ge_of_dense fun ρ hρ ↦ csInf_le ⟨0, fun _ h ↦ h.1⟩
    ⟨by linarith, fun z hz hzρ ↦ ?_⟩
  exact eq_zero_of_lt_norm hsol hc₀ hA hδ hctl ht hz.2.1 (by linarith)

/-- **Support control** (Chen and Hou, Part I, Section 6.5, after [chen2019finite2, Section
9.3.5]). Under `IsSupportControlled` with `c_l ≥ c₀ > 0` and a particle field growing at most
like `c_l ‖x‖ + A (1 + ‖x‖)^(1 - δ)`, for every `t ∈ [0, T)`,
`C_l(t) (1 + S(t)) ≤ ((1 + S(0))^δ + A / c₀)^(1/δ) C_l(0)`,
with `S` the support size of Definition 6.2 on the cells of period `2`. It keeps the support,
in physical variables, within a multiple of the initial scale. Proof: `one_add_supportRadius_le`
bounds `1 + S(t)` by `exp (∫₀ᵗ c_l)` times the constant, and `scale_eq_mul_exp` gives
`C_l(t) = C_l(0) exp (-∫₀ᵗ c_l)`. -/
theorem scale_mul_one_add_supportSize_le
    (hsol : IsRescaledSolutionOn sol scale cl cω cθ (Ico 0 T))
    {c₀ A δ : ℝ} (hc₀ : 0 < c₀) (hA : 0 ≤ A) (hδ : 0 < δ)
    {v : ℝ → ℝ^2 → ℝ^2} {ρ₁ ρ₂ : ℝ} (hctl : IsSupportControlled sol scale cl cω cθ v T c₀ A δ ρ₁ ρ₂)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    scale t * (1 + supportSize sol 2 scale t) ≤
      ((1 + supportSize sol 2 scale 0) ^ δ + A / c₀) ^ (1 / δ) * scale 0 := by
  have hT : 0 < T := ht.1.trans_lt ht.2
  set R₀ := supportRadius sol 2 (scale 0) 0
  have hR₀0 : 0 ≤ R₀ := Real.sInf_nonneg fun _ h ↦ h.1
  set S₀ := supportSize sol 2 scale 0 with hS₀def
  have hS₀ : S₀ = max R₀ 1 := by simp only [S₀, supportSize, max_self, R₀]
  have hR₀S₀ : R₀ ≤ S₀ := hS₀ ▸ le_max_left _ _
  have hS₀1 : 1 ≤ S₀ := hS₀ ▸ le_max_right _ _
  set I := ∫ r in (0)..t, cl r
  have hcl0 : ∀ s ∈ Icc 0 t, 0 ≤ cl s := fun s hs ↦
    hc₀.le.trans (hctl.le_cl s ⟨hs.1, hs.2.trans_lt ht.2⟩)
  have hE : 1 ≤ Real.exp I := Real.one_le_exp_iff.2 (intervalIntegral.integral_nonneg ht.1 hcl0)
  -- The constant `Φ = ((1 + S(0))^δ + A / c₀)^(1/δ)` is at least `1 + S(0)`.
  set Φ := ((1 + S₀) ^ δ + A / c₀) ^ (1 / δ)
  have hbS : 0 ≤ 1 + S₀ := by linarith
  have hΦ1 : 1 + S₀ ≤ Φ := by
    calc 1 + S₀ = ((1 + S₀) ^ δ) ^ (1 / δ) := by
          rw [← Real.rpow_mul hbS, mul_one_div_cancel hδ.ne', Real.rpow_one]
      _ ≤ Φ := Real.rpow_le_rpow (Real.rpow_nonneg hbS _)
          (by linarith [div_nonneg hA hc₀.le]) (by positivity)
  have hpow : (1 + R₀) ^ δ ≤ (1 + S₀) ^ δ :=
    Real.rpow_le_rpow (by linarith) (by linarith) hδ.le
  have hΦR : ((1 + R₀) ^ δ + A / c₀) ^ (1 / δ) ≤ Φ :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  -- The bound of the support radius gives `1 + S(t) ≤ exp (∫₀ᵗ c_l) Φ`.
  have hRt := one_add_supportRadius_le hsol hc₀ hA hδ hctl ht
  have hEΦ : 1 + S₀ ≤ Real.exp I * Φ := by nlinarith
  have hS : 1 + supportSize sol 2 scale t ≤ Real.exp I * Φ := by
    have hRt' : 1 + supportRadius sol 2 (scale t) t ≤ Real.exp I * Φ :=
      hRt.trans (mul_le_mul_of_nonneg_left hΦR (Real.exp_pos _).le)
    have h : max (max (supportRadius sol 2 (scale t) t) R₀) 1 ≤ Real.exp I * Φ - 1 :=
      max_le (max_le (by linarith) (by linarith)) (by linarith)
    change 1 + max (max (supportRadius sol 2 (scale t) t) R₀) 1 ≤ _
    linarith
  -- The scale is `C_l(0) exp (-∫₀ᵗ c_l)`, so the two exponentials cancel.
  have hscale := scale_eq_mul_exp hsol hctl.continuousOn_cl ht
  have hc0 := hsol.scale_pos 0 ⟨le_rfl, hT⟩
  rw [hscale]
  calc scale 0 * Real.exp (-I) * (1 + supportSize sol 2 scale t)
      ≤ scale 0 * Real.exp (-I) * (Real.exp I * Φ) :=
        mul_le_mul_of_nonneg_left hS (mul_nonneg hc0.le (Real.exp_pos _).le)
    _ = Φ * scale 0 := by
        rw [show scale 0 * Real.exp (-I) * (Real.exp I * Φ) =
          scale 0 * Φ * (Real.exp (-I) * Real.exp I) by ring, ← Real.exp_add, neg_add_cancel,
          Real.exp_zero]
        ring

end

end Euler.BoundaryBlowup
