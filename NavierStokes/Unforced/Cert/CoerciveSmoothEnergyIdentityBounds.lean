/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveSmoothEnergyIdentityDefs
public import NavierStokes.Unforced.Cert.ExtendedCoerciveDefsLemmas

/-!
# At almost every time a smooth perturbation has the integrability of the energy identity

A smooth perturbation has finite integrals over a period only, while the energy identity is first
proved at a fixed time and needs integrability in space at that time.
`Breakdown.Coercive.SmoothEnergyIdentityInternal.slice_bounds_ae` passes from one to the other: for
a smooth perturbation `v`, the six functions of `SliceBounds P v σ` are integrable in space for
almost every `σ` in `[0, 1]`. They are `|v|²/(1 + |y|)²`, `‖∇v‖²`, `‖∇²v‖²`, `|T v|²`, `‖∇(T v)‖²`
and `‖∇∂_σ v‖²`, with `T v` the transport part.
`Breakdown.Coercive.SmoothEnergyIdentityInternal.slice_identity_ae` uses the result.

## Motivation

The energy identity is proved first at a fixed time, by integration by parts in space. This
needs several functions to be integrable in space at that time. The class of smooth
perturbations gives integrals over a period only. This module passes from the period to
almost every time. It serves the coercive estimate of a certificate (question `unforced`). The
chains coercive and cell reach it.

## The idea

By the theorem of Tonelli, a continuous nonnegative function on `ℝ × ℝ³` whose integral over
`[0, 1] × ℝ³` is finite is integrable in space at almost every time of `[0, 1]`. The module
applies this to the six functions of `SliceBounds`: `|v|²/(1 + |y|)²`, `‖∇v‖²`, `‖∇²v‖²`, `|T v|²`,
`‖∇(T v)‖²` and `‖∇∂_σ v‖²`, where `T v` is the transport part. Their integrals over a period are
finite by the definition of a smooth perturbation, and they are continuous because `v` is
smooth in `(σ, y)`.

## Main results

* **all** `Breakdown.Coercive.SmoothEnergyIdentityInternal.slice_bounds_ae`: for a smooth
  perturbation `v`, `SliceBounds P v σ` holds for almost every `σ` in `[0, 1]`.
* **general lemma** `Breakdown.Coercive.SmoothEnergyIdentityInternal.Bounds.slice_of_joint`: a
  nonnegative `f(σ, y)`, continuous in `(σ, y)`, with finite integral over one period, is
  integrable in `y` for almost every `σ` in `[0, 1]`.
* **general lemma** `Breakdown.joint_fderiv` (in `NavierStokes.Unforced.Space.Calculus`),
  `Breakdown.joint_time` (in `NavierStokes.Unforced.Space.Calculus`),
  `Breakdown.Coercive.joint_transport` (in `NavierStokes.Unforced.Cert.ExtendedCoerciveDefsLemmas`):
  if a field is smooth in `(σ, y)`, so are its space derivative, its time derivative and its
  transport part.

## Relations

`Breakdown.Coercive.SmoothEnergyIdentityInternal.SliceBounds` is defined in
`NavierStokes.Unforced.Cert.CoerciveSmoothEnergyIdentityDefs`. The main result is used by
`Breakdown.Coercive.SmoothEnergyIdentityInternal.slice_identity_ae` and in
`NavierStokes.Unforced.Cert.ExtendedCoerciveEnergyIdentity`.

## What stays open

Nothing: the statements hold for every smooth perturbation.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Filter Topology

noncomputable section

namespace Breakdown

namespace Coercive

namespace SmoothEnergyIdentityInternal

open EnergyIdentityInternal

namespace Bounds

/-- A nonnegative `f(σ, y)`, continuous in `(σ, y)`, with finite integral over one period, is
integrable in `y` for almost every `σ` in `[0, 1]`. -/
theorem slice_of_joint (f : ℝ → Space → ℝ) (hf : Continuous (fun z : ℝ × Space => f z.1 z.2))
    (h0 : ∀ σ y, 0 ≤ f σ y) (hfin : periodLIntegral f < ⊤) :
    ∀ᵐ σ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), Integrable (fun y => f σ y) := by
  have hm : Measurable (fun z : ℝ × Space => ENNReal.ofReal (f z.1 z.2)) :=
    ENNReal.measurable_ofReal.comp hf.measurable
  have hmeas : Measurable (fun σ => ∫⁻ y, ENNReal.ofReal (f σ y)) := hm.lintegral_prod_right'
  have hne : (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (f σ y)) ≠ ⊤ := hfin.ne
  have hae := ae_lt_top hmeas hne
  filter_upwards [hae] with σ hσ
  have hc : Continuous (fun y => f σ y) := hf.comp (continuous_const.prodMk continuous_id)
  refine ⟨hc.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun y => h0 σ y))]
  exact hσ

end Bounds

open Bounds in
/-- For a smooth perturbation `v`, `SliceBounds P v σ` holds for almost every `σ` in `[0, 1]`.
`SliceBounds P v σ` says that `|v|²/(1 + |y|)²`, `|∇v|²`, `|∇²v|²`, `|transportPart P v|²`,
`|∇(transportPart P v)|²` and `|∇∂_σ v|²` are integrable over `ℝ³` at the time `σ`. -/
theorem slice_bounds_ae (P : ℝ) (v : ℝ → Space → Space) (hv : IsSmoothPerturbation P v) :
    ∀ᵐ σ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), SliceBounds P v σ := by
  have hs := hv.smooth
  have c0 : Continuous (fun z : ℝ × Space => v z.1 z.2) := hs.continuous
  have c1 := (joint_fderiv hs).continuous
  have c2 := (joint_fderiv (F := fun σ x => fderiv ℝ (v σ) x) (joint_fderiv hs)).continuous
  have cT := (joint_transport P hs).continuous
  have cT1 := (joint_fderiv (joint_transport P hs)).continuous
  have cS1 := (joint_fderiv (F := fun σ x => deriv (fun s => v s x) σ) (joint_time hs)).continuous
  have cw : Continuous (fun z : ℝ × Space => ‖v z.1 z.2‖ ^ 2 / (1 + ‖z.2‖) ^ 2) := by
    refine (c0.norm.pow 2).div ((continuous_const.add continuous_snd.norm).pow 2) (fun z => ?_)
    positivity
  have a0 := slice_of_joint (fun σ y => ‖v σ y‖ ^ 2 / (1 + ‖y‖) ^ 2) cw
    (fun σ y => by positivity) hv.weighted_finite
  have e1 : ∀ σ y, ‖iteratedFDeriv ℝ 1 (v σ) y‖ ^ 2 = ‖fderiv ℝ (v σ) y‖ ^ 2 := fun σ y => by
    rw [norm_iteratedFDeriv_one]
  have e2 : ∀ σ y, ‖iteratedFDeriv ℝ 2 (v σ) y‖ ^ 2 =
      ‖fderiv ℝ (fun x => fderiv ℝ (v σ) x) y‖ ^ 2 := fun σ y => by
    have h := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 1) (f := v σ) (x := y)
    rw [norm_iteratedFDeriv_one] at h
    rw [show ‖iteratedFDeriv ℝ 2 (v σ) y‖ = ‖fderiv ℝ (fun x => fderiv ℝ (v σ) x) y‖ from h.symm]
  have eT0 : ∀ σ y, ‖iteratedFDeriv ℝ 0 (transportPart P v σ) y‖ ^ 2 = ‖transportPart P v σ y‖ ^ 2 :=
    fun σ y => by rw [norm_iteratedFDeriv_zero]
  have eT1 : ∀ σ y, ‖iteratedFDeriv ℝ 1 (transportPart P v σ) y‖ ^ 2 =
      ‖fderiv ℝ (transportPart P v σ) y‖ ^ 2 := fun σ y => by rw [norm_iteratedFDeriv_one]
  have eS1 : ∀ σ y, ‖iteratedFDeriv ℝ 1 (fun x => deriv (fun s => v s x) σ) y‖ ^ 2 =
      ‖fderiv ℝ (fun x => deriv (fun s => v s x) σ) y‖ ^ 2 := fun σ y => by rw [norm_iteratedFDeriv_one]
  have f1 := hv.derivatives_finite 1 le_rfl
  have f2 := hv.derivatives_finite 2 (by norm_num)
  have fT0 := hv.transport_finite 0
  have fT1 := hv.transport_finite 1
  have fS1 := hv.time_derivatives_finite 1 le_rfl
  simp only [e1] at f1
  simp only [e2] at f2
  simp only [eT0] at fT0
  simp only [eT1] at fT1
  simp only [eS1] at fS1
  have a1 := slice_of_joint (fun σ y => ‖fderiv ℝ (v σ) y‖ ^ 2) (c1.norm.pow 2)
    (fun σ y => by positivity) f1
  have a2 := slice_of_joint (fun σ y => ‖fderiv ℝ (fun x => fderiv ℝ (v σ) x) y‖ ^ 2) (c2.norm.pow 2)
    (fun σ y => by positivity) f2
  have aT0 := slice_of_joint (fun σ y => ‖transportPart P v σ y‖ ^ 2) (cT.norm.pow 2)
    (fun σ y => by positivity) fT0
  have aT1 := slice_of_joint (fun σ y => ‖fderiv ℝ (transportPart P v σ) y‖ ^ 2) (cT1.norm.pow 2)
    (fun σ y => by positivity) fT1
  have aS1 := slice_of_joint (fun σ y => ‖fderiv ℝ (fun x => deriv (fun s => v s x) σ) y‖ ^ 2)
    (cS1.norm.pow 2) (fun σ y => by positivity) fS1
  filter_upwards [a0, a1, a2, aT0, aT1, aS1] with σ h0 h1 h2 h3 h4 h5
  exact ⟨h0, h1, h2, h3, h4, h5⟩

end SmoothEnergyIdentityInternal

end Coercive

end Breakdown
